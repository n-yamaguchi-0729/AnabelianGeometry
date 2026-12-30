module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.SchemeTheory.ProjectiveSpace.PuncturedProjectiveLineGeometry

/-! # Local properties of an original genus-zero chart -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A compact integral open in the geometric projective line is normal and
locally Noetherian, and its chart is quasi-compact and quasi-separated. -/
theorem rationalOriginalChart_geometry
    (κ : Type) [Field κ] {U : Scheme} [IsIntegral U] [CompactSpace U]
    (j : U ⟶ projectiveLineScheme κ) [IsOpenImmersion j] :
    IsNormalIntegral U ∧ IsLocallyNoetherian U ∧ QuasiCompact j ∧ QuasiSeparated j := by
  let : IsIntegrallyClosed Γ(Spec (.of κ), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of κ)).symm.commRingCatIsoToRingEquiv
  let : SmoothOfRelativeDimension 1 (π κ 1) := projectiveLine_smoothOfRelativeDimension κ
  let : Smooth (π κ 1) := SmoothOfRelativeDimension.smooth 1 (π κ 1)
  let f := j ≫ π κ 1
  let : Smooth f := inferInstanceAs (Smooth (j ≫ π κ 1))
  have hN : IsNormalIntegral U := IsNormalIntegral.of_stalks U
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk f x).2)
  have hL : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian f
  exact ⟨hN, hL, quasiCompact_of_compactSpace j, inferInstance⟩

end AnabelianGeometry.WeightFiltration
