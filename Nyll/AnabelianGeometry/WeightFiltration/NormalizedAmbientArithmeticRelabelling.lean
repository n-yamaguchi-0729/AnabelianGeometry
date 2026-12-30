module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.AlignedAmbientArithmeticComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedFirstChartTransport
public import Nyll.AnabelianGeometry.WeightFiltration.SharedKummerArithmeticLabel

/-! # The chosen arithmetic markings at the shared normalized point -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem coefficientProjectionConjugator_sharedKummerLabel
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

/-- The chosen arithmetic marking changes along the actual coefficient-linear
source path by the ratio of its two literal Kummer labels. -/
theorem arithmeticFundamentalGroupHom_linear_source_path_label
    (k κ Ω Λ : Type u) [Field k] [Field κ] [Field Ω] [Field Λ]
    [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsSepClosed Ω] [IsSepClosed Λ]
    [Algebra k Ω] [Algebra k Λ] [Algebra κ Ω] [Algebra κ Λ]
    [IsScalarTower k κ Ω] [IsScalarTower k κ Λ]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ X)
    (a : Ω ≃ₐ[κ] Λ)
    (h : Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫ x = y)
    (hx : x ≫ f = ξ k Ω) (hy : y ≫ f = ξ k Λ) (z : Aut (fiber x)) :
    let e := Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op
    let t := fiberSourceIso x e ≪≫ eqToIso (congrArg fiber h)
    let d := sharedKummerArithmeticLabel k κ Λ * (sharedKummerArithmeticLabel k κ Ω)⁻¹
    arithmeticFundamentalGroupHom k κ f y (continuousConjAut t z) =
      d * arithmeticFundamentalGroupHom k κ f x z * d⁻¹ := by
  intro e t d
  have hp := coefficientProjection_source_path k κ Ω Λ f x y a h hx hy z
  change coefficientProjection k κ Λ f y hy (continuousConjAut t z) =
    coefficientProjection k κ Ω f x hx z at hp
  rw [arithmeticFundamentalGroupHom_eq_conjugate_coefficientProjection k κ Λ f y hy,
    arithmeticFundamentalGroupHom_eq_conjugate_coefficientProjection k κ Ω f x hx, hp,
    coefficientProjectionConjugator_sharedKummerLabel k κ Λ f y hy,
    coefficientProjectionConjugator_sharedKummerLabel k κ Ω f x hx]
  dsimp only [d]
  group

/-- After comparing both normalized charts at the same coefficient label,
the common label cancels from the multiplier. -/
theorem normalized_correction_unit
    {Γ U : Type*} [Group Γ] [CommGroup U] (χ : Γ →* U)
    (native₁ native₂ common : Γ) (u : U) :
    χ ((common * native₂⁻¹)⁻¹) * u * χ (common * native₁⁻¹) =
      χ native₂ * u * (χ native₁)⁻¹ := by
  simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
  calc
    _ = (χ common * (χ common)⁻¹) * (χ native₂ * u * (χ native₁)⁻¹) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel, one_mul]

/-- Conjugations by two elements with the same arithmetic label give the
same result on equal primary classes of the actual geometric kernel. -/
theorem primary_conjugation_eq_of_same_arithmetic_label
    {P Γ : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [Group Γ]
    (q : P →* Γ) (c d : P) (hcd : q c = q d)
    (a b : q.ker) (hab : TopologicalAbelianization.mk _ a = TopologicalAbelianization.mk _ b) :
    TopologicalAbelianization.mk _ (Subgroup.conjNormalContinuousMulEquiv q.ker c a) =
      TopologicalAbelianization.mk _ (Subgroup.conjNormalContinuousMulEquiv q.ker d b) := by
  let C := Subgroup.conjNormalContinuousMulEquiv q.ker c
  let D := Subgroup.conjNormalContinuousMulEquiv q.ker d
  let w : q.ker := ⟨c * d⁻¹, by
    change q (c * d⁻¹) = 1
    rw [map_mul, map_inv, hcd, mul_inv_cancel]⟩
  have hpoint : C b = w * D b * w⁻¹ := by
    apply Subtype.ext
    change c * b.val * c⁻¹ = (c * d⁻¹) * (d * b.val * d⁻¹) * (c * d⁻¹)⁻¹
    group
  have hEq : TopologicalAbelianization.mk _ (C a) = TopologicalAbelianization.mk _ (C b) :=
    (TopologicalAbelianization.congr_apply_mk C a).symm.trans
      ((congrArg (TopologicalAbelianization.congr C) hab).trans
        (TopologicalAbelianization.congr_apply_mk C b))
  refine hEq.trans ?_
  rw [hpoint, map_mul, map_mul, map_inv,
    mul_comm (TopologicalAbelianization.mk _ w) (TopologicalAbelianization.mk _ (D b)),
    mul_inv_cancel_right]

/-- Pointwise normalized primary transport along two actual marked
repointings. The comparison uses the same source and target parameters
and acts on their scalar indices by the corrected common unit. -/
theorem normalized_transport_primary_unit
    {P Q P' Q' Γ R : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P']
    [Group Q'] [TopologicalSpace Q'] [IsTopologicalGroup Q']
    [Group Γ] [CommMonoid R]
    (p : P →* Γ) (q : Q →* Γ) (p' : P' →* Γ) (q' : Q' →* Γ)
    (β : OverQuotientEquiv p q) (s : OverQuotientEquiv p p') (t : OverQuotientEquiv q q')
    (f : R → p.ker) (g : R → q.ker) (f' : R → p'.ker) (g' : R → q'.ker)
    (u v₁ v₂ : Rˣ) :
    let βK := kernelContinuousMulEquiv β.val p q β.property
    let sK := kernelContinuousMulEquiv s.val p p' s.property
    let tK := kernelContinuousMulEquiv t.val q q' t.property
    (∀ z, TopologicalAbelianization.mk _ (sK (f z)) =
      TopologicalAbelianization.mk _ (f' (v₁.val * z))) →
    (∀ z, TopologicalAbelianization.mk _ (tK (g z)) =
      TopologicalAbelianization.mk _ (g' (v₂.val * z))) →
    (∀ z, TopologicalAbelianization.mk _ (βK (f z)) =
      TopologicalAbelianization.mk _ (g (u.val * z))) →
    let β' := (s.symm.trans β).trans t
    let βK' := kernelContinuousMulEquiv β'.val p' q' β'.property
    ∀ z, TopologicalAbelianization.mk _ (βK' (f' z)) =
      TopologicalAbelianization.mk _ (g' ((v₂ * u * v₁⁻¹).val * z)) := by
  intro βK sK tK hs ht hβ β' βK' z
  let w := v₁⁻¹.val * z
  have hw : v₁.val * w = z := by
    dsimp only [w]
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hSource : TopologicalAbelianization.mk _ (βK' (sK (f w))) =
      TopologicalAbelianization.mk _ (βK' (f' z)) := by
    have h := (hs w).trans (congrArg (fun a => TopologicalAbelianization.mk _ (f' a)) hw)
    exact (TopologicalAbelianization.congr_apply_mk βK' (sK (f w))).symm.trans
      ((congrArg (TopologicalAbelianization.congr βK') h).trans
        (TopologicalAbelianization.congr_apply_mk βK' (f' z)))
  have hSquare : βK' (sK (f w)) = tK (βK (f w)) :=
    OverQuotientEquiv.transport_kernel_apply s t β (f w)
  have hTarget : TopologicalAbelianization.mk _ (tK (βK (f w))) =
      TopologicalAbelianization.mk _ (tK (g (u.val * w))) :=
    (TopologicalAbelianization.congr_apply_mk tK (βK (f w))).symm.trans
      ((congrArg (TopologicalAbelianization.congr tK) (hβ w)).trans
        (TopologicalAbelianization.congr_apply_mk tK (g (u.val * w))))
  have hr : v₂.val * (u.val * w) = (v₂ * u * v₁⁻¹).val * z := by
    simp only [w, Units.val_mul, mul_assoc]
  exact hSource.symm.trans ((congrArg (TopologicalAbelianization.mk _) hSquare).trans
    (hTarget.trans ((ht (u.val * w)).trans
      (congrArg (fun a => TopologicalAbelianization.mk _ (g' a)) hr))))

end AnabelianGeometry.WeightFiltration
