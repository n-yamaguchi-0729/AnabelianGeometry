/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.ZeroSchemeIdealCompEq
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleZeroSchemeIdealTensorHom

/-! # Three translates as a cubic section -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open scoped CategoryTheory.MonObj

private theorem unionSection {X : Scheme.{u}} {A B C : X.Modules}
    (ha : IsInvertible A) (hb : IsInvertible B) (e : A ⊗ B ≅ C)
    (s : 𝟙_ X.Modules ⟶ A) (r : 𝟙_ X.Modules ⟶ B) :
    ∃ z : 𝟙_ X.Modules ⟶ C, (zeroSchemeIdeal z).support =
      (zeroSchemeIdeal s).support ⊔ (zeroSchemeIdeal r).support := by
  refine ⟨((λ_ (𝟙_ X.Modules)).inv ≫ (s ⊗ₘ r)) ≫ e.hom, ?_⟩
  rw [zeroSchemeIdeal_comp_eq_of_isIso, ha.zeroSchemeIdeal_tensorHom hb,
    Scheme.IdealSheafData.support_mul]

theorem exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq
    (k : Type u) [Field k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hsq : ∀ x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
      Nonempty (
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫
          x)).left).obj L ⊗
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫
          y)).left).obj L ≅
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫
          (x * y))).left).obj L ⊗
        L))
    (θ : 𝟙_ X.Modules ⟶ L)
    (a b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    ∃ s : 𝟙_ X.Modules ⟶ L.tensorPow 3,
      ((Scheme.Modules.zeroSchemeIdeal s).support : Set X) =
        (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ a)).left.base ⁻¹'
            ((Scheme.Modules.zeroSchemeIdeal θ).support : Set X) ∪
          (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ b)).left.base ⁻¹'
            ((Scheme.Modules.zeroSchemeIdeal θ).support : Set X) ∪
          (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (a * b)⁻¹)).left.base ⁻¹'
            ((Scheme.Modules.zeroSchemeIdeal θ).support : Set X) := by
  let shift (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) : X ⟶ X :=
    (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ x)).left
  let P := fun x => (pullback (shift x)).obj L
  let v := fun x => pullbackUnitHom (shift x) θ
  have hv (x) : ((zeroSchemeIdeal (v x)).support : Set X) =
      (shift x).base ⁻¹' ((zeroSchemeIdeal θ).support : Set X) := by
    rw [show zeroSchemeIdeal (v x) = _ from (hL.comap_zeroSchemeIdeal (shift x) θ).symm,
      Scheme.IdealSheafData.support_comap]
    rfl
  have hp (x) : IsInvertible (P x) := hL.pullback (shift x)
  obtain ⟨w, hw⟩ := unionSection (hp a) (hp b) (hsq a b).some (v a) (v b)
  let c := (a * b)⁻¹
  have cancel : shift (a * b * c) = 𝟙 X := by
    unfold c shift
    rw [mul_inv_cancel, MonObj.comp_one, mul_one]
    rfl
  let unitIso : P (a * b * c) ≅ 𝟙_ X.Modules ⊗ L :=
    (pullbackCongr cancel).app L ≪≫ (pullbackId X).app L ≪≫ (λ_ L).symm
  let square : P (a * b) ⊗ P c ≅ L.tensorPow 2 :=
    (hsq (a * b) c).some ≪≫ whiskerRightIso unitIso L
  let cube : (P (a * b) ⊗ L) ⊗ P c ≅ L.tensorPow 3 :=
    (α_ _ _ _) ≪≫ whiskerLeftIso _ (β_ L (P c)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso square L
  obtain ⟨z, hz⟩ := unionSection ((hp (a * b)).tensor hL) (hp c) cube w (v c)
  refine ⟨z, ?_⟩
  rw [hz, hw, TopologicalSpace.Closeds.coe_sup, TopologicalSpace.Closeds.coe_sup,
    hv a, hv b, hv c]

end AlgebraicGeometry.Scheme.Modules
