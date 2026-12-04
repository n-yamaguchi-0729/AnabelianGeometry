module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.CoefficientProjectionTower
public import Nyll.AnabelianGeometry.WeightFiltration.ArithmeticAlignedCoefficientEmbedding
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticConstantFieldStrictTransport
public import Nyll.GaloisCohomology.Kummer.Concrete.GaloisClosureConjugation
public import Nyll.GaloisCohomology.FieldTheory.AbFaithfulness.FinitelyGeneratedSolvableQuotients
public import Nyll.GaloisCohomology.FieldTheory.AbFaithfulness.TorallyKummerFaithful
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ActualMetabelianAbelianization
public import Nyll.AnabelianGeometry.WeightFiltration.SharedKummerArithmeticLabel

/-! # The coefficient correction on an aligned, native finite constant cover -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.KummerTheory
open ProCGroups ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem equality_of_conjugations_of_center_eq_bot
    {G : Type*} [Group G] (hc : Subgroup.center G = ⊥)
    (a b : G) (h : ∀ x, a * x * a⁻¹ = b * x * b⁻¹) : a = b := by
  have hcentral : a⁻¹ * b ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    calc
      x * (a⁻¹ * b) = a⁻¹ * (a * x * a⁻¹) * b := by group
      _ = a⁻¹ * (b * x * b⁻¹) * b := congrArg (fun z => a⁻¹ * z * b) (h x)
      _ = a⁻¹ * b * x := by group
  exact inv_mul_eq_one.mp (Subgroup.mem_bot.mp (hc ▸ hcentral))

/-- The chosen field comparison of an aligned original point already has
the exact coefficient label. -/
theorem coefficientProjectionConjugator_eq_one_of_aligned
    (k κ Ω : Type u) [Field k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    [Algebra k Ω] [Algebra κ Ω] [IsScalarTower k κ Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : Spec (.of Ω) ⟶ X)
    (hx : x ≫ f = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hx)).symm =
      ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm) :
    coefficientProjectionConjugator k κ Ω f x hx = 1 := by
  let t := (nonempty_fiber_iso (x ≫ f) (ξ k κ)).some
  have h : (coefficientFiberComparison k κ Ω f x hx).symm = t.symm := by
    change (eqToIso (congrArg fiber hx) ≪≫ (fieldFiberExtensionIso k κ Ω).symm).symm = _
    rw [Iso.trans_symm, Iso.symm_symm_eq]
    exact halign
  unfold coefficientProjectionConjugator
  rw [h, Iso.symm_self_id]
  exact map_one _

/-- The chosen arithmetic comparison at the literal coefficient point
has the common Kummer label of that point. -/
theorem coefficientProjectionConjugator_eq_shared_label
    (k κ Ω : Type u) [Field k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    [Algebra k Ω] [Algebra κ Ω] [IsScalarTower k κ Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : Spec (.of Ω) ⟶ X)
    (hx : x ≫ f = ξ k Ω) :
    coefficientProjectionConjugator k κ Ω f x hx = sharedKummerArithmeticLabel k κ Ω := by
  have h (z : Spec (.of Ω) ⟶ Spec (.of k)) (hz : z = ξ k Ω) :
      (eqToIso (congrArg fiber hz)).symm ≪≫ (nonempty_fiber_iso z (ξ k κ)).some =
      (nonempty_fiber_iso (ξ k Ω) (ξ k κ)).some := by
    subst z
    exact Iso.refl_trans _
  unfold coefficientProjectionConjugator sharedKummerArithmeticLabel coefficientFiberComparison
  rw [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, h (x ≫ f) hx]

private theorem aligned_constantCover_correction_conjugation
    (k E κ Ω : Type u) [Field k] [Field E] [Field κ] [Field Ω]
    [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
    [IsSepClosure k κ] [IsSepClosure E κ] [IsSepClosed κ] [IsSepClosed Ω]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    [Algebra k Ω] [Algebra E Ω] [Algebra κ Ω]
    [IsScalarTower k κ Ω] [IsScalarTower E κ Ω] [IsScalarTower k E Ω]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]
    (x : Spec (.of Ω) ⟶ X) (hx : x ≫ f = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hx)).symm =
      ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm)
    (σ : Gal(κ/E)) :
    let a := arithmeticConstantFieldComparisonOverE k E κ f x
    let b := sharedKummerArithmeticLabel E κ Ω
    a * σ * a⁻¹ = b * σ * b⁻¹ := by
  let A := originalConstantFieldCover k E
  let Y := ((pullback f).obj A).left
  let c : Y ⟶ Spec (.of E) := Limits.pullback.fst A.hom f
  let a : Y ⟶ X := ((pullback f).obj A).hom
  let y := arithmeticConstantFieldLift k E κ f x
  let hpoint : y ≫ a = x := arithmeticConstantFieldLift_comp k E κ f x
  have ha : a ≫ f = c ≫ ξ k E := Limits.pullback.condition.symm
  have hy : y ≫ c = ξ E Ω :=
    (arithmeticConstantFieldLift_coefficient_eq_of_alignedComparison
      k E κ Ω f x hx halign).trans (fieldGeometricPoint_comp E κ Ω)
  let : GeometricallyConnected c := MorphismProperty.of_isPullback (P := @GeometricallyConnected)
    (IsPullback.of_hasPullback A.hom f).flip ‹GeometricallyConnected f›
  let Q := arithmeticFundamentalGroupHom E κ c y
  let P := coefficientProjection E κ Ω c y hy
  let C := arithmeticConstantFieldComparisonOverE k E κ f x
  let D := coefficientProjectionConjugator E κ Ω c y hy
  let r := AlgEquiv.restrictScalarsHom (A := κ) (S := E) k
  have hD (z : Aut (fiber y)) : Q z = D * P z * D⁻¹ :=
    arithmeticFundamentalGroupHom_eq_conjugate_coefficientProjection E κ Ω c y hy z
  have hC (z : Aut (fiber y)) : Q z = C * P z * C⁻¹ := by
    have hbase := coefficientProjectionConjugator_eq_one_of_aligned k κ Ω f x hx halign
    have hn := arithmeticFundamentalGroupHom_eq_conjugate_coefficientProjection k κ Ω f x hx
      (pointedFundamentalGroupHom a y x hpoint z)
    rw [hbase, one_mul, inv_one, mul_one] at hn
    have hTower := coefficientProjection_tower k E κ Ω f c a ha y x hpoint hy hx z
    have hArrow := arithmeticFundamentalGroupHom_pointed_comp k κ a f y x hpoint z
    have hK : arithmeticFundamentalGroupHom k κ (a ≫ f) y z = r (P z) :=
      hArrow.symm.trans (hn.trans hTower)
    have hcomp := (arithmeticConstantFieldLift_qE_comparison k E κ f x z).1
    apply AlgEquiv.restrictScalars_injective k
    change r (Q z) = r (C * P z * C⁻¹)
    rw [map_mul, map_mul, map_inv]
    change r (Q z) = C.restrictScalars k * r (P z) * (C.restrictScalars k)⁻¹
    have hCorr : C.restrictScalars k = fieldExtensionComparisonConjugator k E κ (y ≫ c) :=
      arithmeticConstantFieldComparisonOverE_restrictScalars k E κ f x
    rw [hCorr]
    exact hcomp.trans (congrArg (fun z₀ => fieldExtensionComparisonConjugator k E κ (y ≫ c) *
      z₀ * (fieldExtensionComparisonConjugator k E κ (y ≫ c))⁻¹) hK)
  have hp : Function.Surjective P := by
    intro σ
    obtain ⟨z, hz⟩ := arithmeticFundamentalGroupHom_surjective E κ c y (D * σ * D⁻¹)
    have he := (hD z).symm.trans hz
    refine ⟨z, ?_⟩
    calc
      P z = D⁻¹ * (D * P z * D⁻¹) * D := by group
      _ = D⁻¹ * (D * σ * D⁻¹) * D := congrArg (fun w => D⁻¹ * w * D) he
      _ = σ := by group
  have hCD : C * σ * C⁻¹ = D * σ * D⁻¹ := by
    obtain ⟨z, rfl⟩ := hp σ
    exact (hC z).symm.trans (hD z)
  exact hCD.trans (congrArg (fun t => t * σ * t⁻¹)
    (coefficientProjectionConjugator_eq_shared_label E κ Ω c y hy))

/-- The finite constant-cover correction and the chosen Kummer label have
the same action on all pro-ℓ roots of unity. -/
theorem aligned_constantCover_cyclotomic_eq_sharedKummerLabel
    (k E κ Ω : Type u) [Field k] [Field E] [Field κ] [Field Ω]
    [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
    [IsAlgClosure E κ] [IsSepClosure k κ] [IsSepClosure E κ]
    [IsSepClosed κ] [IsSepClosed Ω] [Infinite E] [Field.FG E]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    [Algebra k Ω] [Algebra E Ω] [Algebra κ Ω]
    [IsScalarTower k κ Ω] [IsScalarTower E κ Ω] [IsScalarTower k E Ω]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]
    (x : Spec (.of Ω) ⟶ X) (hx : x ≫ f = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hx)).symm =
      ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm)
    (ell : ℕ) [Fact ell.Prime] :
    cyclotomicCharacter κ ell (arithmeticConstantFieldComparisonOverE k E κ f x).toRingEquiv =
      cyclotomicCharacter κ ell (sharedKummerArithmeticLabel E κ Ω).toRingEquiv := by
  let G := Gal(AlgebraicClosure E/E)
  let c := _root_.KummerTheory.absoluteGaloisClosureEquiv E κ
  let q := (toMaxSolvQuot G 2).comp c.toMonoidHom
  let a := arithmeticConstantFieldComparisonOverE k E κ f x
  let b := sharedKummerArithmeticLabel E κ Ω
  have hq : Function.Surjective q :=
    (QuotientGroup.mk'_surjective (topDerivedTop G 2)).comp c.surjective
  have hcenter : Subgroup.center (MaxSolvQuot G 2) = ⊥ :=
    center_eq_bot_of_isSlim
      (AbFaithfulness.finitelyGenerated_finiteStepSolvable_slim
        E inferInstance 2 (by decide))
  have hEq : q a = q b := by
    apply equality_of_conjugations_of_center_eq_bot hcenter
    intro σ
    obtain ⟨w, rfl⟩ := hq σ
    simpa only [map_mul, map_inv] using congrArg q
      (aligned_constantCover_correction_conjugation k E κ Ω f x hx halign w)
  let χ : Gal(κ/E) →* ℤ_[ell]ˣ :=
    { toFun := fun g => cyclotomicCharacter κ ell g.toRingEquiv
      map_one' := map_one _
      map_mul' := fun g h => map_mul (cyclotomicCharacter κ ell) g.toRingEquiv h.toRingEquiv }
  let χC : Gal(κ/E) →ₜ* ℤ_[ell]ˣ :=
    ⟨χ, cyclotomicCharacter.continuous ell E κ⟩
  let ψ := TopologicalAbelianization.lift
    (χC.comp (ContinuousMonoidHom.toContinuousMonoidHom c.symm))
  have hValue (g : Gal(κ/E)) : ψ (metabelianAbelianProjection G (q g)) = χ g := by
    change ψ (metabelianAbelianProjection G (toMaxSolvQuot G 2 (c g))) = χ g
    rw [metabelianAbelianProjection_apply_mk, TopologicalAbelianization.lift_apply_mk]
    change χ (c.symm (c g)) = χ g
    rw [c.symm_apply_apply]
  exact (hValue a).symm.trans ((congrArg (ψ ∘ metabelianAbelianProjection G) hEq).trans (hValue b))

end AnabelianGeometry.WeightFiltration
