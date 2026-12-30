/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.IntegralCoefficientLocalization
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.FiniteTypeIntegralPlacesLocalization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterOpenSectionCoverage

/-! # Section coverage at a common degree-one place -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open scoped NumberField TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- The original section cover over a principal open accounts for every
field-valued point after any coefficient map making its defining value a unit. -/
theorem fieldPoint_eq_section_of_unit
    {A B k : Type} [CommRing A] [CommRing B] [Field k] {X : Scheme}
    (g : X ⟶ Spec (.of A)) {J : Type} (s : J → (Spec (.of A) ⟶ X)) (d : A)
    (hCover : ∀ (κ : Type) [Field κ] (x : Spec (.of κ) ⟶ X),
      g (x (IsLocalRing.closedPoint κ)) ∈ PrimeSpectrum.basicOpen d →
      ∃ j, x = (x ≫ g) ≫ s j)
    (f : A →+* B) (hf : IsUnit (f d)) (ρ : B →+* k) (x : Spec (.of k) ⟶ X)
    (hx : x ≫ g = Spec.map (CommRingCat.ofHom (ρ.comp f))) :
    ∃ j, x = (x ≫ g) ≫ s j := by
  apply hCover k x
  change (x ≫ g) (IsLocalRing.closedPoint k) ∈ PrimeSpectrum.basicOpen d
  rw [hx]
  change (ρ.comp f) d ∉ (IsLocalRing.closedPoint k).asIdeal
  exact Ideal.notMem_of_isUnit _ (hf.map ρ)

/-- When the coefficient map preserves the covered open, the original
sections lift every residue point of the same affine parameter algebra. -/
theorem exists_parameterAlgHom_lifting_residue_of_sectionCoverage
    {R T S D k : Type} [CommRing R] [CommRing T] [CommRing S] [CommRing D] [Field k]
    [Algebra R T] [Algebra R S] [Algebra R D] [Algebra R k]
    [Algebra T S] [Algebra T k] [Algebra S k]
    [IsScalarTower R T S] [IsScalarTower R T k] [IsScalarTower R S k] [IsScalarTower T S k]
    {J : Type} (sections : J → D →ₐ[R] T) (d : T) (hd : IsUnit (algebraMap T S d))
    (hCover : ∀ (κ : Type) [Field κ] (x : Spec (.of κ) ⟶ Spec (.of (T ⊗[R] D))),
      (Spec.algebraMap T (T ⊗[R] D)) (x (IsLocalRing.closedPoint κ)) ∈
        PrimeSpectrum.basicOpen d →
      ∃ j, x = (x ≫ Spec.algebraMap T (T ⊗[R] D)) ≫ Spec.map (CommRingCat.ofHom
        (AlgHom.liftEquiv R T D T (sections j)).toRingHom))
    (v : D →ₐ[R] k) :
    ∃ j : J,
      ((Algebra.ofId S k).restrictScalars R).comp
        (((Algebra.ofId T S).restrictScalars R).comp (sections j)) = v := by
  let B := T ⊗[R] D
  let w : B →ₐ[T] k := AlgHom.liftEquiv R T D k v
  let g : Spec (.of B) ⟶ Spec (.of T) := Spec.algebraMap T B
  let x : Spec (.of k) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom w.toRingHom)
  let s (j : J) : B →ₐ[T] T := AlgHom.liftEquiv R T D T (sections j)
  let so (j : J) : Spec (.of T) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (s j).toRingHom)
  have hx : x ≫ g = Spec.map (CommRingCat.ofHom ((algebraMap S k).comp (algebraMap T S))) := by
    change Spec.map (CommRingCat.ofHom w.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap T B)) = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext a
    change w (algebraMap T B a) = algebraMap S k (algebraMap T S a)
    rw [w.commutes, IsScalarTower.algebraMap_apply T S k]
  obtain ⟨j, hj⟩ := fieldPoint_eq_section_of_unit g so d hCover (algebraMap T S) hd
    (algebraMap S k) x hx
  rw [hx] at hj
  change Spec.map (CommRingCat.ofHom w.toRingHom) =
    Spec.map (CommRingCat.ofHom ((algebraMap S k).comp (algebraMap T S))) ≫
      Spec.map (CommRingCat.ofHom (s j).toRingHom) at hj
  rw [← Spec.map_comp] at hj
  have hs : w.toRingHom = ((algebraMap S k).comp (algebraMap T S)).comp (s j).toRingHom :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective hj)
  refine ⟨j, ?_⟩
  ext a
  change algebraMap S k (algebraMap T S (sections j a)) = v a
  have ha := RingHom.congr_fun hs (1 ⊗ₜ[R] a)
  change w (1 ⊗ₜ[R] a) = algebraMap S k (algebraMap T S (s j (1 ⊗ₜ[R] a))) at ha
  have hw : w (1 ⊗ₜ[R] a) = v a :=
    (AlgHom.liftEquiv_tmul v (1 : T) a).trans (one_smul T _)
  have hj' : s j (1 ⊗ₜ[R] a) = sections j a :=
    (AlgHom.liftEquiv_tmul (sections j) (1 : T) a).trans (one_smul T _)
  rw [hw, hj'] at ha
  exact ha.symm

/-- A common degree-one place preserves the chosen open of every member of
a finite family, and every field-valued point there is a reduction of one
of its actual integral sections. -/
theorem exists_degreeOne_place_with_schemeSectionCoverage
    (K : Type) [Field K] [NumberField K] (A : Subalgebra ℤ K) (hA : A.FG)
    {I : Type} [Finite I] (r : I → A) (hr : ∀ i, r i ≠ 0)
    (d : ∀ i, Localization.Away (r i)) (hd : ∀ i, d i ≠ 0)
    (S : Finset A) (hS : ∀ a ∈ S, a ≠ 0) (bad : Finset ℕ)
    (X : I → Scheme) (g : ∀ i, X i ⟶ Spec (.of (Localization.Away (r i))))
    (J : I → Type) (s : ∀ i, J i → (Spec (.of (Localization.Away (r i))) ⟶ X i))
    (hCover : ∀ (i : I) (κ : Type) [Field κ] (x : Spec (.of κ) ⟶ X i),
      g i (x (IsLocalRing.closedPoint κ)) ∈ PrimeSpectrum.basicOpen (d i) →
      ∃ j, x = (x ≫ g i) ≫ s i j) :
    ∃ (p : ℕ), p.Prime ∧ p ∉ bad ∧ ∃ v : HeightOneSpectrum (𝓞 K),
      v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) ∧
      v.asIdeal.inertiaDeg ℤ = 1 ∧ Algebra.IsUnramifiedAt ℤ v.asIdeal ∧
      ∃ f : A →+* v.adicCompletionIntegers K,
        (∀ a : A, (f a : v.adicCompletion K) = algebraMap K (v.adicCompletion K) (a : K)) ∧
        (∀ a ∈ S, IsUnit (f a)) ∧
        ∀ i : I, ∃ f' : Localization.Away (r i) →+* v.adicCompletionIntegers K,
          f'.comp (algebraMap A (Localization.Away (r i))) = f ∧
          ∀ (κ : Type) [Field κ] (ρ : v.adicCompletionIntegers K →+* κ)
            (x : Spec (.of κ) ⟶ X i),
            x ≫ g i = Spec.map (CommRingCat.ofHom (ρ.comp f')) →
            ∃ j, x = (x ≫ g i) ≫ s i j := by
  obtain ⟨p, hp, hpbad, v, hv, hdeg, hram, f, hf, hu, hloc⟩ :=
    AlgebraicNumberTheory.PrimeSelection.exists_degreeOne_integral_place_on_localized_opens
      K A hA r hr d hd S hS bad
  refine ⟨p, hp, hpbad, v, hv, hdeg, hram, f, hf, hu, fun i => ?_⟩
  obtain ⟨f', hcomp, hunit⟩ := hloc i
  refine ⟨f', hcomp, fun κ _ ρ x hx => ?_⟩
  exact fieldPoint_eq_section_of_unit (g i) (s i) (d i) (hCover i) f' hunit ρ x hx


/-- The section coverage at a common good place holds over its original
valuation ring, with the same coefficient embeddings into the number field. -/
theorem exists_original_degreeOne_place_with_schemeSectionCoverage
    (K : Type) [Field K] [NumberField K] (T : Subalgebra ℤ K) (hT : T.FG)
    {I : Type} [Finite I] (r : I → T) (hr : ∀ i, r i ≠ 0)
    (d : ∀ i, Localization.Away (r i)) (hd : ∀ i, d i ≠ 0)
    (S : Finset T) (hS : ∀ a ∈ S, a ≠ 0) (bad : Finset ℕ)
    (X : I → Scheme) (g : ∀ i, X i ⟶ Spec (.of (Localization.Away (r i))))
    (J : I → Type) (s : ∀ i, J i → (Spec (.of (Localization.Away (r i))) ⟶ X i))
    (hCover : ∀ (i : I) (κ : Type) [Field κ] (x : Spec (.of κ) ⟶ X i),
      g i (x (IsLocalRing.closedPoint κ)) ∈ PrimeSpectrum.basicOpen (d i) →
      ∃ j, x = (x ≫ g i) ≫ s i j) :
    ∃ (p : ℕ), p.Prime ∧ p ∉ bad ∧ ∃ v : HeightOneSpectrum (𝓞 K),
      v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) ∧
      v.asIdeal.inertiaDeg ℤ = 1 ∧ Algebra.IsUnramifiedAt ℤ v.asIdeal ∧
      let A := (v.valuation K).valuationSubring
      ∃ f : T →+* A,
        A.subtype.comp f = T.val.toRingHom ∧ (∀ a ∈ S, IsUnit (f a)) ∧
        ∀ i : I, ∃ f' : Localization.Away (r i) →+* A,
          f'.comp (algebraMap T (Localization.Away (r i))) = f ∧ IsUnit (f' (d i)) ∧
          ∀ (κ : Type) [Field κ] (ρ : A →+* κ) (x : Spec (.of κ) ⟶ X i),
            x ≫ g i = Spec.map (CommRingCat.ofHom (ρ.comp f')) →
            ∃ j, x = (x ≫ g i) ≫ s i j := by
  obtain ⟨p, hp, hbad, v, hv, hdeg, hram, f, hf, hu, hloc⟩ :=
    AlgebraicNumberTheory.PrimeSelection.exists_degreeOne_integral_place_on_localized_opens
      K T hT r hr d hd S hS bad
  let A := (v.valuation K).valuationSubring
  obtain ⟨a, ha, hau⟩ :=
    AlgebraicNumberTheory.PrimeSelection.exists_integralCoefficients_in_originalValuationRing
      v T.val.toRingHom f hf
  refine ⟨p, hp, hbad, v, hv, hdeg, hram, a, RingHom.ext ha,
    fun z hz => (hau z).mpr (hu z hz), ?_⟩
  intro i
  obtain ⟨f', hf', hunit⟩ := hloc i
  let L := Localization.Away (r i)
  have hrK : IsUnit (T.val.toRingHom (r i)) :=
    isUnit_iff_ne_zero.mpr (fun h => hr i (Subtype.ext h))
  let ρ : L →+* K := IsLocalization.Away.lift (r i) hrK
  have hρ (z : T) : ρ (algebraMap T L z) = T.val.toRingHom z :=
    IsLocalization.Away.lift_eq (r i) hrK z
  let C := v.adicCompletion K
  have hcomp : (v.adicCompletionIntegers K).subtype.comp f' = (algebraMap K C).comp ρ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (r i))
    apply RingHom.ext
    intro z
    change (f' (algebraMap T L z) : C) = algebraMap K C (ρ (algebraMap T L z))
    have hfBase : f' (algebraMap T L z) = f z := RingHom.congr_fun hf' z
    rw [hρ, hfBase]
    exact hf z
  obtain ⟨a', ha', hau'⟩ :=
    AlgebraicNumberTheory.PrimeSelection.exists_integralCoefficients_in_originalValuationRing
      v ρ f' (fun z => RingHom.congr_fun hcomp z)
  have hbase : a'.comp (algebraMap T L) = a := by
    apply RingHom.ext
    intro z
    apply Subtype.ext
    change (a' (algebraMap T L z) : K) = (a z : K)
    rw [ha', hρ, ha]
  have hunit' : IsUnit (a' (d i)) := (hau' (d i)).mpr hunit
  exact ⟨a', hbase, hunit', fun κ _ u x hx =>
    fieldPoint_eq_section_of_unit (g i) (s i) (d i) (hCover i) a' hunit' u x hx⟩

end AnabelianGeometry.WeightFiltration
