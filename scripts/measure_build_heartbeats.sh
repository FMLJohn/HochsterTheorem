#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
output="${1:-$repo_root/heartbeat-benchmark.json}"
if [[ "$output" != /* ]]; then
  output="$PWD/$output"
fi

command -v jq >/dev/null || { echo 'error: jq is required' >&2; exit 1; }

tmpdir="$(mktemp -d)"
output_tmp=""
trap 'rm -rf "$tmpdir"; if [[ -n "$output_tmp" ]]; then rm -f "$output_tmp"; fi' EXIT
output_tmp="$(mktemp "${output}.XXXXXX")"
cd "$repo_root"

# Build normally first so the measured pass can reuse up-to-date imports.
echo 'Preparing Lean build artifacts…' >&2
lake --log-level=error build

# Ask Lake for the modules of the default HochsterTheorem library.
lake --log-level=error -J query HochsterTheorem:modules \
  | jq -ers '
      if length != 1 or any(.[]; type != "array" or length == 0) then
        error("Lake did not report the default library")
      else
        to_entries[] | .key as $library | .value[]
        | ["./" + gsub("\\."; "/") + ".lean", ($library == 0)] | @tsv
      end
    ' > "$tmpdir/modules.tsv"

while IFS=$'\t' read -r file is_default; do
  printf 'Measuring %s\n' "$file" >&2
  lake --log-level=error setup-file "$file" > "$tmpdir/setup.json"
  lake env lean --run scripts/MeasureHeartbeats.lean "$file" "$tmpdir/setup.json" \
    | jq -ce --arg file "$file" --argjson is_default "$is_default" '
        if (.total_hb | type != "number" or . <= 0) then
          error("Missing heartbeat count for " + $file)
        else
          {file: $file, success: true, default_target: $is_default} + .
        end
      ' >> "$tmpdir/results.jsonl"
done < "$tmpdir/modules.tsv"

jq -es --arg toolchain "$(cat lean-toolchain)" '
  if (map(.file) | unique | length) != length or length == 0 then
    error("Expected a single measurement for each project module")
  else
    {
      lean_toolchain: $toolchain,
      metric: "raw Lean heartbeats for synchronous command processing (parsing, elaboration, checking and linting)",
      files: .,
      summary: {
        files_benchmarked: length,
        files_failed: 0,
        total_hb: (map(.total_hb) | add),
        default_target_total_hb: (map(select(.default_target) | .total_hb) | add),
        largest_profiled_node: (max_by(.largest_profiled_node_hb) | {
          file, hb: .largest_profiled_node_hb, name: .largest_profiled_node_name
        })
      }
    }
  end
' "$tmpdir/results.jsonl" > "$output_tmp"

mv -f -- "$output_tmp" "$output"
printf 'Wrote %s\n' "$output" >&2
jq '.summary' "$output"
