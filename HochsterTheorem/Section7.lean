/-
Copyright (c) 2026 Anonymous Author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Anonymous Author
-/
import HochsterTheorem.Section6

/-!
# The final step in the proof of Hochster's Theorem

This file formalises material from Section 7 of Hochster's paper that is needed for the proof that
all spectral spaces and spectral maps between them arise from the functor `Spec`.

## Main declarations
* `SpectralSpace.firstSWI`: Given a spectral space `X`, `SpectralSpace.firstSWI X` is the space
  with indeterminates `(X, { s : Set X | IsOpen s ∧ IsCompact s }, fun e => e.1)`.
* `SpectralSpace.secondSWI`: For spectral spaces `X` and `Y`, `SpectralSpace.secondSWI X Y` is a
  space with indeterminates. Its underlying space is `X`, its indeterminates are indexed by
  `Q(Y) × Q(X)`, where `Q(Z)` denotes the compact open subsets of `Z` for a space `Z`, and `g` is
  the projection `(U, V) ↦ V`.
* `IsSpectralMap.hochsterSWIHom`: Given a map `f : X → Y` between spectral spaces with
  `hf : IsSpectralMap f`, `hf.hochsterSWIHom` is a morphism of spaces with indeterminates from
  `SpectralSpace.secondSWI X Y` to `SpectralSpace.firstSWI Y`. The underlying map of spaces is `f`.
  On indeterminates, a compact open subset `U ⊆ Y` is sent to `(U, f ⁻¹' U)`.
* `SpectralSpace.firstHochsterRing`: Given a spectral space `X` and a field `k`,
  `SpectralSpace.firstHochsterRing X k` is the underlying ring of the `M`-extension of the spring
  constructed from `SpectralSpace.firstSWI X`.
* `SpectralSpace.secondHochsterRing`: Given spectral spaces `X` and `Y` and a field `k`,
  `SpectralSpace.secondHochsterRing X Y k` is the underlying ring of the `M`-extension of the
  spring constructed from `SpectralSpace.secondSWI X Y`.
* `SpectralSpace.exists_nonempty_homeomorph`: Hochster's Theorem on objects : every spectral space
  is homeomorphic to the prime spectrum of a commutative ring.
* `IsSpectralMap.exist_comap_comp_eq_comp`: Hochster's Theorem on morphisms: every spectral map
  between two spectral spaces is essentially the comap of a ring homomorphism.
-/

open SpectralSpace SpringLike'.isIndex SWICat TopologicalSpace

universe u

namespace SpectralSpace

/-- The space with indeterminates `(X, { s : Set X | IsOpen s ∧ IsCompact s }, fun e => e.1)`. -/
def firstSWI (X : Type*) [TopologicalSpace X] [SpectralSpace X] :
    SWICat where
  X := X
  tX := inferInstance
  spectralSpace := inferInstance
  E := { s : Set X | IsOpen s ∧ IsCompact s }
  g := fun e => e.1
  forall_isCompact e := e.2.2
  forall_isOpen e := e.2.1
  eq_generateFrom := by
    simpa using SpectralSpace.toPrespectralSpace.isTopologicalBasis.eq_generateFrom

/-- A space with indeterminates. Its underlying space is `X`, its indeterminates are indexed by
`Q(Y) × Q(X)`, where `Q(Z)` denotes the compact open subsets of `Z` for a space `Z`, and `g` is the
projection `(U, V) ↦ V`. -/
def secondSWI (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SpectralSpace X] [SpectralSpace Y] : SWICat where
  X := X
  tX := inferInstance
  spectralSpace := inferInstance
  E := { s : Set Y | IsOpen s ∧ IsCompact s } × { s : Set X | IsOpen s ∧ IsCompact s }
  g := fun e => e.2.1
  forall_isCompact e := e.2.2.2
  forall_isOpen e := e.2.2.1
  eq_generateFrom := by
    rw [(SpectralSpace.toPrespectralSpace (X := X)).isTopologicalBasis.eq_generateFrom]
    congr
    ext s
    rw [← (SpectralSpace.toPrespectralSpace (X := X)).isTopologicalBasis.eq_generateFrom]
    exact ⟨fun ⟨hs1, hs2⟩ => ⟨(⟨Set.univ, isOpen_univ, isCompact_univ⟩, ⟨s, hs1, hs2⟩), rfl⟩,
      fun ⟨e, hes⟩ => hes ▸ ⟨e.2.2.1, e.2.2.2⟩⟩

end SpectralSpace

/-- A morphism of spaces with indeterminates from `SpectralSpace.secondSWI X Y` to
`SpectralSpace.firstSWI Y`. The underlying map of spaces is `f`. On indeterminates, a compact open
subset `U ⊆ Y` is sent to `(U, f ⁻¹' U)`. -/
def IsSpectralMap.hochsterSWIHom {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SpectralSpace X] [SpectralSpace Y] {f : X → Y} (hf : IsSpectralMap f) :
    (secondSWI X Y).Hom (firstSWI Y) where
  f := f
  isSpectralMap := hf
  r s := (s, ⟨f ⁻¹' s.1, hf.continuous.isOpen_preimage s.1 s.2.1,
    hf.isCompact_preimage_of_isOpen s.2.1 s.2.2⟩)
  injective _ _ h := congrArg Prod.fst h
  comp_eq_comp := rfl

namespace SpectralSpace

/-- The underlying ring of the `M`-extension of the spring constructed from
`SpectralSpace.firstSWI X`. -/
def firstHochsterRing (X k : Type*) [TopologicalSpace X] [SpectralSpace X] [Field k] :=
  (springLike'_mapRingHomToPiFractionRing_isIndex k (firstSWI X)).iSupExtForV.springLike.spring.A

noncomputable instance (X k : Type*) [TopologicalSpace X] [SpectralSpace X] [Field k] :
    CommRing (firstHochsterRing X k) := by
  delta firstHochsterRing
  infer_instance

/-- The underlying ring of the `M`-extension of the spring constructed from
`SpectralSpace.secondSWI X Y`. -/
def secondHochsterRing (X Y k : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SpectralSpace X] [SpectralSpace Y] [Field k] :=
  (springLike'_mapRingHomToPiFractionRing_isIndex k (secondSWI X Y)).iSupExtForV.springLike.spring.A

noncomputable instance (X Y k : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SpectralSpace X] [SpectralSpace Y] [Field k] :
    CommRing (secondHochsterRing X Y k) := by
  delta secondHochsterRing
  infer_instance

/-- This is Hochster's Theorem on objects : every spectral space is homeomorphic to the prime
spectrum of a commutative ring. -/
theorem exists_nonempty_homeomorph (X : Type u) [TopologicalSpace X] [SpectralSpace X] :
    ∃ R : Type u, ∃ _ : CommRing R, Nonempty (X ≃ₜ PrimeSpectrum R) :=
  ⟨firstHochsterRing X ℚ, inferInstance,
    ⟨(iSupExtForV_springLike_spring_isAffine_of_isSimple
      (((firstSWI X).springLike' ℚ).mapRingHomToPiFractionRingIsSimple
        ((firstSWI X).closureRangeUnionIsSimple ℚ))
      ((firstSWI X).springLike'_mapRingHomToPiFractionRing_isIndex ℚ)).homeomorph⟩⟩

end SpectralSpace

/-- This is Hochster's Theorem on morphisms: every spectral map between two spectral spaces is
essentially the comap of a ring homomorphism. -/
theorem IsSpectralMap.exist_comap_comp_eq_comp
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [SpectralSpace X] [SpectralSpace Y] {f : X → Y} (hf : IsSpectralMap f) :
    ∃ S T : Type u, ∃ _ : CommRing S, ∃ _ : CommRing T, ∃ h : S →+* T,
      ∃ h₁ : X ≃ₜ PrimeSpectrum T, ∃ h₂ : Y ≃ₜ PrimeSpectrum S,
        PrimeSpectrum.comap h ∘ h₁ = h₂ ∘ f := by
  have h1 := iSupExtForV_springLike_spring_isAffine_of_isSimple
    (((secondSWI X Y).springLike' ℚ).mapRingHomToPiFractionRingIsSimple
      ((secondSWI X Y).closureRangeUnionIsSimple ℚ))
    ((secondSWI X Y).springLike'_mapRingHomToPiFractionRing_isIndex ℚ)
  have h2 := iSupExtForV_springLike_spring_isAffine_of_isSimple
    (((firstSWI Y).springLike' ℚ).mapRingHomToPiFractionRingIsSimple
      ((firstSWI Y).closureRangeUnionIsSimple ℚ))
    ((firstSWI Y).springLike'_mapRingHomToPiFractionRing_isIndex ℚ)
  let H := (hf.hochsterSWIHom.closureUnionIsIndHom ℚ).iSupExtForV
    (springLike'_mapRingHomToPiFractionRing_isIndex ℚ (secondSWI X Y))
    (springLike'_mapRingHomToPiFractionRing_isIndex ℚ (firstSWI Y))
  let h := H.h.codRestrict _ ((hf.hochsterSWIHom.closureUnionIsIndHom ℚ).iSupExtForV
    (springLike'_mapRingHomToPiFractionRing_isIndex ℚ (secondSWI X Y))
    (springLike'_mapRingHomToPiFractionRing_isIndex ℚ (firstSWI Y))).forall_mem
  exact ⟨firstHochsterRing Y ℚ, secondHochsterRing X Y ℚ, inferInstance, inferInstance,
    h, h1.homeomorph, h2.homeomorph, H.comap_comp_homeomorph_of_isAffine h1 h2⟩

/-- A strengthening of Hochster's Theorem on morphisms: every spectral map between spectral
spaces is, up to homeomorphisms, induced by the comap of a ring homomorphism, and the two
rings can moreover be chosen to be reduced. The reducedness conclusion is implicit in Hochster's
construction, although it is not stated explicitly in the original theorem.

This declaration was added after the human formaliser had seen the corresponding
strengthened statement in the AI formalisation, in order to test how readily the
independently developed human formalisation could be extended to it. Compared with
the proof of `IsSpectralMap.exist_comap_comp_eq_comp`, this extension requires only
two additional lines supplying the reducedness witnesses; all preceding declarations
in the human development were formalised independently of the AI formalisation. -/
theorem IsSpectralMap.exist_comap_comp_eq_comp'
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [SpectralSpace X] [SpectralSpace Y] {f : X → Y} (hf : IsSpectralMap f) :
    ∃ S T : Type u, ∃ _ : CommRing S, ∃ _ : CommRing T, ∃ _ : IsReduced S, ∃ _ : IsReduced T,
      ∃ h : S →+* T, ∃ h₁ : X ≃ₜ PrimeSpectrum T, ∃ h₂ : Y ≃ₜ PrimeSpectrum S,
        PrimeSpectrum.comap h ∘ h₁ = h₂ ∘ f := by
  have h1 := iSupExtForV_springLike_spring_isAffine_of_isSimple
    (((secondSWI X Y).springLike' ℚ).mapRingHomToPiFractionRingIsSimple
      ((secondSWI X Y).closureRangeUnionIsSimple ℚ))
    ((secondSWI X Y).springLike'_mapRingHomToPiFractionRing_isIndex ℚ)
  have h2 := iSupExtForV_springLike_spring_isAffine_of_isSimple
    (((firstSWI Y).springLike' ℚ).mapRingHomToPiFractionRingIsSimple
      ((firstSWI Y).closureRangeUnionIsSimple ℚ))
    ((firstSWI Y).springLike'_mapRingHomToPiFractionRing_isIndex ℚ)
  let H := (hf.hochsterSWIHom.closureUnionIsIndHom ℚ).iSupExtForV
    (springLike'_mapRingHomToPiFractionRing_isIndex ℚ (secondSWI X Y))
    (springLike'_mapRingHomToPiFractionRing_isIndex ℚ (firstSWI Y))
  let h := H.h.codRestrict _ ((hf.hochsterSWIHom.closureUnionIsIndHom ℚ).iSupExtForV
    (springLike'_mapRingHomToPiFractionRing_isIndex ℚ (secondSWI X Y))
    (springLike'_mapRingHomToPiFractionRing_isIndex ℚ (firstSWI Y))).forall_mem
  exact ⟨firstHochsterRing Y ℚ, secondHochsterRing X Y ℚ, inferInstance, inferInstance,
    ((firstSWI Y).springLike'_mapRingHomToPiFractionRing_isIndex ℚ).iSupExtForV.isReduced,
    ((secondSWI X Y).springLike'_mapRingHomToPiFractionRing_isIndex ℚ).iSupExtForV.isReduced,
    h, h1.homeomorph, h2.homeomorph, H.comap_comp_homeomorph_of_isAffine h1 h2⟩
