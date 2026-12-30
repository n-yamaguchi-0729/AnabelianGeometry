/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterSplitFamily
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedSchemeSectionsAtNumberFieldPlace
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CommonPoleLocalizationStages
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FinitelyGeneratedPrimeValuation

/-! # Lifting split affine parameter points at one original valuation -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open scoped NumberField TensorProduct

namespace AnabelianGeometry.WeightFiltration

private theorem exists_covered_parameterRingHom_lift
    {R U D A κ : Type} [CommRing R] [CommRing U] [CommRing D] [CommRing A] [Field κ]
    [Algebra R U] [Algebra R D]
    {J : Type} (sec : J → D →ₐ[R] U) (f : R →+* A) (f' : U →+* A)
    (hf' : f'.comp (algebraMap R U) = f) (ρ : A →+* κ) (u : D →+* κ)
    (hBase : u.comp (algebraMap R D) = ρ.comp f) :
    let B := U ⊗[R] D
    let g := Spec.algebraMap U B
    let e (j : J) : B →ₐ[U] U := AlgHom.liftEquiv R U D U (sec j)
    (∀ x : Spec (.of κ) ⟶ Spec (.of B),
      x ≫ g = Spec.map (CommRingCat.ofHom (ρ.comp f')) →
        ∃ j, x = (x ≫ g) ≫ Spec.map (CommRingCat.ofHom (e j).toRingHom)) →
    ∃ z : D →+* A, z.comp (algebraMap R D) = f ∧ ρ.comp z = u := by
  intro B g e hFibre
  let : Algebra R κ := (ρ.comp f).toAlgebra
  let vAlg : U →ₐ[R] κ :=
    { toRingHom := ρ.comp f'
      commutes' := fun t => congrArg (fun k : R →+* A => ρ (k t)) hf' }
  let uAlg : D →ₐ[R] κ :=
    { toRingHom := u, commutes' := RingHom.congr_fun hBase }
  let w : B →ₐ[R] κ := Algebra.TensorProduct.lift vAlg uAlg (fun _ _ => Commute.all _ _)
  let x : Spec (.of κ) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom w.toRingHom)
  have hRing : w.toRingHom.comp (algebraMap U B) = ρ.comp f' := by
    apply RingHom.ext
    intro t
    change w (t ⊗ₜ[R] (1 : D)) = vAlg t
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  have hx : x ≫ g = Spec.map (CommRingCat.ofHom (ρ.comp f')) := by
    change Spec.map (CommRingCat.ofHom w.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap U B)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hRing]
  obtain ⟨j, hj⟩ := hFibre x hx
  let z := f'.comp (sec j).toRingHom
  refine ⟨z, ?_, ?_⟩
  · apply RingHom.ext
    intro t
    change f' (sec j (algebraMap R D t)) = f t
    rw [AlgHom.commutes]
    exact RingHom.congr_fun hf' t
  · rw [hx] at hj
    change Spec.map (CommRingCat.ofHom w.toRingHom) =
      Spec.map (CommRingCat.ofHom (ρ.comp f')) ≫
        Spec.map (CommRingCat.ofHom (e j).toRingHom) at hj
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at hj
    have hAlg : w.toRingHom = (ρ.comp f').comp (e j).toRingHom :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective hj)
    apply RingHom.ext
    intro t
    have hValue := RingHom.congr_fun hAlg ((1 : U) ⊗ₜ[R] t)
    change w ((1 : U) ⊗ₜ[R] t) = ρ (f' (e j ((1 : U) ⊗ₜ[R] t))) at hValue
    have hw : w ((1 : U) ⊗ₜ[R] t) = u t := by
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    have he : e j ((1 : U) ⊗ₜ[R] t) = sec j t :=
      (AlgHom.liftEquiv_tmul (sec j) (1 : U) t).trans (one_smul U _)
    rw [hw, he] at hValue
    exact hValue.symm

private theorem exists_degreeOne_place_lifting_parameterSections
    (K : Type) [Field K] [NumberField K] (T : Subalgebra ℤ K) (hT : T.FG)
    {I : Type} [Finite I] (D : I → Type) [∀ i, CommRing (D i)] [∀ i, Algebra T (D i)]
    (S : Finset T) (hS : ∀ a ∈ S, a ≠ 0) (bad : Finset ℕ)
    (J : I → Type) (r : I → T) (hr : ∀ i, r i ≠ 0)
    (sec : ∀ i, J i → D i →ₐ[T] Localization.Away (r i))
    (d : ∀ i, Localization.Away (r i)) (hd : ∀ i, d i ≠ 0)
    (hCov : ∀ (i : I) (κ : Type) [Field κ],
      let U := Localization.Away (r i)
      let B := U ⊗[T] (D i)
      let g := Spec.algebraMap U B
      ∀ (x : Spec (.of κ) ⟶ Spec (.of B)),
        g (x (IsLocalRing.closedPoint κ)) ∈ PrimeSpectrum.basicOpen (d i) →
          ∃ j : J i, x = (x ≫ g) ≫ Spec.map (CommRingCat.ofHom
            (AlgHom.liftEquiv T U (D i) U (sec i j)).toRingHom)) :
    ∃ (p : ℕ), p.Prime ∧ p ∉ bad ∧ ∃ v : HeightOneSpectrum (𝓞 K),
      v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) ∧
      v.asIdeal.inertiaDeg ℤ = 1 ∧ Algebra.IsUnramifiedAt ℤ v.asIdeal ∧
      let A := (v.valuation K).valuationSubring
      ∃ f : T →+* A,
        A.subtype.comp f = T.val.toRingHom ∧ (∀ a ∈ S, IsUnit (f a)) ∧
        ∀ (i : I) (κ : Type) [Field κ] (ρ : A →+* κ) (u : D i →+* κ),
          u.comp (algebraMap T (D i)) = ρ.comp f →
          ∃ z : D i →+* A, z.comp (algebraMap T (D i)) = f ∧ ρ.comp z = u := by
  let U (i : I) := Localization.Away (r i)
  let B (i : I) := U i ⊗[T] (D i)
  let X (i : I) := Spec (.of (B i))
  let g (i : I) : X i ⟶ Spec (.of (U i)) := Spec.algebraMap (U i) (B i)
  let e (i : I) (j : J i) : B i →ₐ[U i] U i := AlgHom.liftEquiv T (U i) (D i) (U i) (sec i j)
  let s (i : I) (j : J i) : Spec (.of (U i)) ⟶ X i := Spec.map (CommRingCat.ofHom (e i j).toRingHom)
  obtain ⟨p, hp, hbad, v, hv, hdeg, hram, f, hf, hu, hCoverage⟩ :=
    exists_original_degreeOne_place_with_schemeSectionCoverage
      K T hT r hr d hd S hS bad X g J s hCov
  let A := (v.valuation K).valuationSubring
  refine ⟨p, hp, hbad, v, hv, hdeg, hram, f, hf, hu, ?_⟩
  intro i κ hκ ρ u hBase
  obtain ⟨f', hf', _, hFibre⟩ := hCoverage i
  have hFieldCover := hFibre κ ρ
  exact exists_covered_parameterRingHom_lift (R := T) (U := U i) (D := D i)
    (sec i) f f' hf' ρ u hBase hFieldCover


/-- A common degree-one place can be chosen so that every residue point
of each actual parameter algebra lifts to the original valuation ring. -/
theorem exists_degreeOne_place_lifting_splitAffineParameters
    (K : Type) [Field K] [NumberField K] (T : Subalgebra ℤ K) (hT : T.FG)
    [IsFractionRing T K]
    {I : Type} [Finite I] (D : I → Type) [∀ i, CommRing (D i)]
    [∀ i, Algebra T (D i)] [∀ i, Algebra.FiniteType T (D i)]
    [∀ i, Algebra.IsFiniteSplit K (K ⊗[T] (D i))]
    (S : Finset T) (hS : ∀ a ∈ S, a ≠ 0) (bad : Finset ℕ) :
    ∃ (p : ℕ), p.Prime ∧ p ∉ bad ∧ ∃ v : HeightOneSpectrum (𝓞 K),
      v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) ∧
      v.asIdeal.inertiaDeg ℤ = 1 ∧ Algebra.IsUnramifiedAt ℤ v.asIdeal ∧
      let A := (v.valuation K).valuationSubring
      ∃ f : T →+* A,
        A.subtype.comp f = T.val.toRingHom ∧ (∀ a ∈ S, IsUnit (f a)) ∧
        ∀ (i : I) (κ : Type) [Field κ] (ρ : A →+* κ) (u : D i →+* κ),
          u.comp (algebraMap T (D i)) = ρ.comp f →
          ∃ z : D i →+* A, z.comp (algebraMap T (D i)) = f ∧ ρ.comp z = u := by
  let : Algebra.FiniteType ℤ T := T.fg_iff_finiteType.mp hT
  let : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℤ T
  let J (i : I) := (K ⊗[T] (D i)) →ₐ[K] K
  choose r hr sec d hd hCov using fun i =>
    exists_away_finiteTypeAlgebra_genericPointCoverage (R := T) (K := K) (D := D i)
  have hPlace := exists_degreeOne_place_lifting_parameterSections K T hT D S hS bad
    J r hr sec d hd hCov
  exact hPlace


private theorem exists_primeResidueValuation_containing_nestedLocalizations
    (K : Type) [Field K] [CharZero K] (T : Subalgebra ℤ K) (hT : T.FG)
    [IsFractionRing T K] {I : Type} [Finite I]
    (r : I → T) (hr : ∀ i, r i ≠ 0)
    (d : ∀ i, Localization.Away (r i)) (hd : ∀ i, d i ≠ 0) (bad : Finset ℕ) :
    ∃ (p : ℕ), p.Prime ∧ p ∉ bad ∧
      ∃ v : Valuation K (WithZero (Multiplicative ℤ)), v.IsRankOneDiscrete ∧
        Nonempty (IsLocalRing.ResidueField v.valuationSubring ≃+* ZMod p) ∧
        ∃ f : T →+* v.valuationSubring,
          v.valuationSubring.subtype.comp f = T.val.toRingHom ∧
          ∀ i, ∃ f' : Localization.Away (r i) →+* v.valuationSubring,
            f'.comp (algebraMap T _) = f ∧ IsUnit (f' (d i)) := by
  obtain ⟨S, hTS, hS, hFrac, e, e₀, hBoth⟩ :=
    exists_common_fg_coefficientRing_of_nestedPoleLocalizations K T hT r hr d hd
  let _ : Algebra T S := (Subalgebra.inclusion hTS).toRingHom.toAlgebra
  let _ : IsFractionRing S K := hFrac
  obtain ⟨p, hp, hpBad, v, hv, t, ht, he⟩ :=
    exists_primeResidueValuation_of_finiteType_model S hS bad
  let f := t.comp (Subalgebra.inclusion hTS).toRingHom
  have hf : v.valuationSubring.subtype.comp f = T.val.toRingHom := by
    rw [← RingHom.comp_assoc, ht]
    rfl
  refine ⟨p, hp, hpBad, v, hv, he, f, hf, ?_⟩
  intro i
  let U := Localization.Away (r i)
  let W := Localization.Away (d i)
  let _ : Algebra T W := ((algebraMap U W).comp (algebraMap T U)).toAlgebra'
    (fun _ _ => mul_comm _ _)
  let f' : U →+* v.valuationSubring := t.comp (e₀ i).toRingHom
  have hf' : f'.comp (algebraMap T U) = f := by
    apply RingHom.ext
    intro z
    exact congrArg t ((e₀ i).commutes z)
  have hUnit : IsUnit (f' (d i)) := by
    change IsUnit (t (e₀ i (d i)))
    rw [← hBoth]
    exact (IsLocalization.Away.algebraMap_isUnit (S := W) (d i)).map
      (t.comp (e i).toRingHom)
  exact ⟨f', hf', hUnit⟩

private theorem exists_parameterRingHom_lift_of_unit
    {T U D A κ : Type} [CommRing T] [CommRing U] [CommRing D] [CommRing A] [Field κ]
    [Algebra T U] [Algebra T D]
    {J : Type} (sec : J → D →ₐ[T] U) (d : U)
    (hCov : ∀ (L : Type) [Field L],
      let B := U ⊗[T] D
      let G := Spec.algebraMap U B
      ∀ x : Spec (.of L) ⟶ Spec (.of B),
        G (x (IsLocalRing.closedPoint L)) ∈ PrimeSpectrum.basicOpen d →
          ∃ j, x = (x ≫ G) ≫ Spec.map (CommRingCat.ofHom
            (AlgHom.liftEquiv T U D U (sec j)).toRingHom))
    (f : T →+* A) (f' : U →+* A) (hf' : f'.comp (algebraMap T U) = f)
    (hUnit : IsUnit (f' d)) (ρ : A →+* κ) (u : D →+* κ)
    (hBase : u.comp (algebraMap T D) = ρ.comp f) :
    ∃ z : D →+* A, z.comp (algebraMap T D) = f ∧ ρ.comp z = u := by
  let B := U ⊗[T] D
  let G := Spec.algebraMap U B
  let s (j : _) : Spec (.of U) ⟶ Spec (.of B) :=
    Spec.map (CommRingCat.ofHom (AlgHom.liftEquiv T U D U (sec j)).toRingHom)
  have hFibre (x : Spec (.of κ) ⟶ Spec (.of B))
      (hx : x ≫ G = Spec.map (CommRingCat.ofHom (ρ.comp f'))) :
      ∃ j, x = (x ≫ G) ≫ s j :=
    fieldPoint_eq_section_of_unit G s d hCov f' hUnit ρ x hx
  exact exists_covered_parameterRingHom_lift sec f f' hf' ρ u hBase hFibre

/-- A prime-residue valuation on the original fraction field can be chosen
so every residue point of each split generic parameter algebra lifts to it. -/
theorem exists_primeResidueValuation_lifting_splitAffineParameters
    (K : Type) [Field K] [CharZero K] (T : Subalgebra ℤ K) (hT : T.FG)
    [IsFractionRing T K]
    {I : Type} [Finite I] (D : I → Type) [∀ i, CommRing (D i)]
    [∀ i, Algebra T (D i)] [∀ i, Algebra.FiniteType T (D i)]
    [∀ i, Algebra.IsFiniteSplit K (K ⊗[T] (D i))]
    (bad : Finset ℕ) :
    ∃ (p : ℕ), p.Prime ∧ p ∉ bad ∧
      ∃ v : Valuation K (WithZero (Multiplicative ℤ)), v.IsRankOneDiscrete ∧
        Nonempty (IsLocalRing.ResidueField v.valuationSubring ≃+* ZMod p) ∧
        ∃ f : T →+* v.valuationSubring,
          v.valuationSubring.subtype.comp f = T.val.toRingHom ∧
          ∀ (i : I) (κ : Type) [Field κ] (ρ : v.valuationSubring →+* κ) (u : D i →+* κ),
            u.comp (algebraMap T (D i)) = ρ.comp f →
            ∃ z : D i →+* v.valuationSubring, z.comp (algebraMap T (D i)) = f ∧
              ρ.comp z = u := by
  let _ : Algebra.FiniteType ℤ T := T.fg_iff_finiteType.mp hT
  let _ : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℤ T
  choose r hr sec d hd hCov using fun i =>
    exists_away_finiteTypeAlgebra_genericPointCoverage (R := T) (K := K) (D := D i)
  obtain ⟨p, hp, hpBad, v, hv, he, f, hf, hOpen⟩ :=
    exists_primeResidueValuation_containing_nestedLocalizations K T hT r hr d hd bad
  refine ⟨p, hp, hpBad, v, hv, he, f, hf, ?_⟩
  intro i κ hκ ρ u hBase
  obtain ⟨f', hf', hUnit⟩ := hOpen i
  exact exists_parameterRingHom_lift_of_unit
    (T := T) (U := Localization.Away (r i)) (D := D i) (A := v.valuationSubring)
    (sec i) (d i) (hCov i) f f' hf' hUnit ρ u hBase

end AnabelianGeometry.WeightFiltration
