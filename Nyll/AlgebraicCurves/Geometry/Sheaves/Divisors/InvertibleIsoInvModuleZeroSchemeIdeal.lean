/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleDualIsoModuleZeroSchemeIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoEvAppTensorUnit

public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.SchemeTheory.Modules.Sections.BidualEvaluation
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionRightUnitor

/-! # Identifying the distinguished section under biduality -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open AlgebraicCurves.Geometry.Sheaves.Proofs
  Scheme_IdealSheafData_IsInvertible_zeroSchemeIdeal_invModuleSection.ZeroSchemeCanonMC

theorem IsInvertible.exists_iso_invModule_zeroSchemeIdeal {X : Scheme.{u}} {M : X.Modules}
    (hM : IsInvertible M) (s : 𝟙_ X.Modules ⟶ M) (hZ : (zeroSchemeIdeal s).IsInvertible) :
    ∃ e : M ≅ (zeroSchemeIdeal s).invModule,
      s ≫ e.hom = (zeroSchemeIdeal s).invModuleSection := by
  let I := zeroSchemeIdeal s
  obtain ⟨ψ, hψ⟩ := hM.exists_dual_iso_module_zeroSchemeIdeal s hZ
  have : IsIso (toBidual M) := by
    rw [toBidual_eq]
    exact hM.isIso_ev_app_and_isIso_curry_braiding_ev.2
  have inclusion : ψ.inv ≫ sectionDual s = I.moduleι := by
    rw [← hψ, Iso.inv_hom_id_assoc]
  refine ⟨asIso (toBidual M) ≪≫ dualMapIso ψ, ?_⟩
  apply ihom_hom_ext
  intro U m v
  obtain ⟨a, rfl⟩ := (smul_unitSection_bijective (U := U)).surjective v
  erw [Hom.app_smul, Hom.app_smul, ihomEval_smul_right, ihomEval_smul_right]
  apply congrArg (fun z : Γ(𝟙_ X.Modules, U) => a • z)
  change ihomEval I.module (𝟙_ X.Modules) U m
    (((MonoidalClosed.pre ψ.inv).app (𝟙_ X.Modules)).app U
      ((toBidual M).app U (s.app U (unitSection U)))) =
    ihomEval I.module (𝟙_ X.Modules) U m
      ((MonoidalClosed.curry' I.moduleι).app U (unitSection U))
  rw [ihomEval_pre_app, toBidual_eval, MonoidalClosed.curry', ihomEval_curry_app]
  have eval := congrArg (fun f : I.module ⟶ 𝟙_ X.Modules => f.app U m) inclusion
  change (MonoidalClosed.unitIsoSelf (𝟙_ X.Modules)).hom.app U
    (((MonoidalClosed.pre s).app (𝟙_ X.Modules)).app U (ψ.inv.app U m)) = I.moduleι.app U m at eval
  rw [unitIsoSelf_hom_app, ihomEval_pre_app] at eval
  rw [eval]
  change _ = I.moduleι.app U ((ρ_ I.module).hom.app U
    (tensorSections (M := 𝟙_ X.Modules) m (1 : Γ(X, U))))
  rw [rightUnitor_hom_app_tensorSections, one_smul]

end AlgebraicGeometry.Scheme.Modules
