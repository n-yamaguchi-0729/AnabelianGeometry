/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveSectionInvModulePowKerNotMemSupport
public import Nyll.AlgebraicCurves.Geometry.Curves.TwoAffineFibreRiemannRochGenus

/-! # Avoidance on the entire section by specialization -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve

universe u

namespace AlgebraicGeometry.SmoothProperCurve

open NeronModelInfra CategoryTheory.MonoidalCategory

theorem exists_forall_le_exists_section_invModule_disjoint_of_twoAffineOpenCover
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (𝒱 : C.TwoAffineOpenCover) :
    ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m →
      ∃ s : 𝟙_ C.Modules ⟶ (ε.val.ker ^ m).invModule,
        ∀ x ∈ Set.range ε.val.base, x ∉ (Scheme.Modules.zeroSchemeIdeal s).support := by
  obtain ⟨g, genus⟩ := exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover
    R c 𝒱
  refine ⟨max (2 * g) 1, fun m hm => ?_⟩
  obtain ⟨bound, positive⟩ := max_le_iff.mp hm
  obtain ⟨s, avoid⟩ := exists_section_invModule_pow_ker_notMem_support_of_isMaximal
    R c ε 𝒱 g genus m bound positive (IsLocalRing.closedPoint R)
      (IsLocalRing.maximalIdeal.isMaximal R)
  refine ⟨s, ?_⟩
  rintro _ ⟨x, rfl⟩ hx
  exact avoid (((IsLocalRing.specializes_closedPoint x).map ε.val.base.hom.continuous).mem_closed
    (Scheme.Modules.zeroSchemeIdeal s).support.isClosed hx)

end AlgebraicGeometry.SmoothProperCurve
