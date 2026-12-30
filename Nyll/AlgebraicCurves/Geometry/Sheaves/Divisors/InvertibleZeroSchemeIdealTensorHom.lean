/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealEqSpan
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality
public import Mathlib.Tactic.Choose

/-! # Multiplication of vanishing ideals in common local frames -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

private theorem frameCoefficient {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    {m : Γ(M, U)} (hm : IsFrameOn m U) (s : 𝟙_ X.Modules ⟶ M) :
    ∃ a : Γ(X, U), s.app U (unitSection U) = a • m := by
  obtain ⟨a, ha, _⟩ := hm.existsUnique le_rfl le_rfl (s.app U (unitSection U))
  change a • M.presheaf.map (𝟙 (Opposite.op U)) m = _ at ha
  rw [M.presheaf.map_id] at ha
  exact ⟨a, ha.symm⟩

theorem IsInvertible.zeroSchemeIdeal_tensorHom
    {X : Scheme.{u}} {L M : X.Modules} (hL : Scheme.Modules.IsInvertible L) (hM :
      Scheme.Modules.IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ L) (s' : 𝟙_ X.Modules ⟶ M) :
    Scheme.Modules.zeroSchemeIdeal ((λ_ (𝟙_ X.Modules)).inv ≫ (s ⊗ₘ s')) =
      Scheme.Modules.zeroSchemeIdeal s * Scheme.Modules.zeroSchemeIdeal s' := by
  classical
  have localEq (x : X) : ∃ U : X.affineOpens, x ∈ U.val ∧
      (zeroSchemeIdeal ((λ_ (𝟙_ X.Modules)).inv ≫ (s ⊗ₘ s'))).ideal U =
        (zeroSchemeIdeal s * zeroSchemeIdeal s').ideal U := by
    obtain ⟨V, p, q, hx, hp, hq⟩ := hL.commonFrames hM x
    obtain ⟨a, ha⟩ := frameCoefficient hp s
    obtain ⟨b, hb⟩ := frameCoefficient hq s'
    obtain ⟨_, ⟨W, hw, rfl⟩, hy, sub⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
    let U : X.affineOpens := ⟨W, hw⟩
    refine ⟨U, hy, ?_⟩
    let l := λ_ (𝟙_ X.Modules)
    have split : l.inv.app V (unitSection V) = tensorSections (unitSection V) (unitSection V) := by
      have h := leftUnitor_hom_app_tensorSections (N := 𝟙_ X.Modules) (1 : Γ(X, V)) (unitSection V)
      rw [one_smul] at h
      exact (congrArg (l.inv.app V) h.symm).trans
        (ConcreteCategory.congr_hom (congrArg (fun k => Hom.app k V) l.hom_inv_id) _)
    have product : (l.inv ≫ (s ⊗ₘ s')).app V (unitSection V) = (a * b) • tensorSections p q := by
      change (s ⊗ₘ s').app V (l.inv.app V (unitSection V)) = _
      rw [split, tensorHom_app_tensorSections, ha, hb, tensorSections_smul_left,
        tensorSections_smul_right, mul_smul]
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
      hL.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul p hp s a ha U sub,
      hM.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul q hq s' b hb U sub,
      (hL.tensor hM).ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul _ (hp.tensorSections hq)
        _ _ product U sub, Ideal.span_singleton_mul_span_singleton, map_mul]
  choose U cover eq using localEq
  exact Scheme.IdealSheafData.ext_of_iSup_eq_top U
    (top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, cover x⟩) eq

end AlgebraicGeometry.Scheme.Modules
