/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqAlgEquiv
public import Nyll.AlgebraicCurves.Geometry.AlgEquivFunctionFieldIso
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.CommonNormalizedLowCharts

/-! # The degree bound on the geometric generic fibre of a marked model -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.SmoothProperCurve AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

variable {E : Type} [Field E] (L : Type) [Field L] [Algebra E L] {T : Subalgebra ℤ E}
  {C U : Scheme} {c : C ⟶ Spec (.of E)} {j : U ⟶ C}
  {M : Type} {s : M → (Spec (.of E) ⟶ C)} (C₀ : MarkedOpenModel T c j s)

/-- Twice the genus on the geometric fibre used by the pole charts. -/
def markedModelPoleDegree : ℕ := by
  let _ : Algebra T L := ((algebraMap E L).comp (algebraMap T E)).toAlgebra
  have : IsProper C₀.base := C₀.proper
  have : SmoothOfRelativeDimension 1 C₀.base := C₀.smooth
  have : Smooth C₀.base := C₀.smooth.smooth
  have : GeometricallyConnected C₀.base := C₀.connected
  have : GeometricallyIntegral C₀.base :=
    Smooth.geometricallyIntegral_of_geometricallyConnected C₀.base
  exact markedPoleDegreeMinimum (L := L) C₀.base

/-- The degree needed for the geometric pole chart is calculated on the
original proper generic curve, independently of the spread-out model. -/
theorem markedModelPoleDegree_eq [IsAlgClosed L] [IsIntegral C] [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] :
    markedModelPoleDegree L C₀ = 2 * geometricGenus E c := by
  let _ : Algebra T L := ((algebraMap E L).comp (algebraMap T E)).toAlgebra
  have : Smooth C₀.base := C₀.smooth.smooth
  have : GeometricallyConnected C₀.base := C₀.connected
  have : GeometricallyIntegral C₀.base :=
    Smooth.geometricallyIntegral_of_geometricallyConnected C₀.base
  have hcomp : (algebraMap E L).comp (algebraMap T E) = algebraMap T L := rfl
  let b := specMap E L
  let a := specMap T L
  have hcoeff : b ≫ Spec.algebraMap T E = a := by
    change Spec.map (CommRingCat.ofHom (algebraMap E L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap T E)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp]
  have hcart : IsPullback (pullback.fst c b ≫ C₀.comparison) (pullback.snd c b) C₀.base a :=
    hcoeff ▸ (IsPullback.of_hasPullback c b).paste_horiz C₀.properSquare
  let _ : Algebra L (pullback c b).functionField :=
    (baseToFunctionField (pullback.snd c b)).toAlgebra
  let _ : Algebra L (pullback C₀.base a).functionField :=
    (baseToFunctionField (pullback.snd C₀.base a)).toAlgebra
  obtain ⟨φ⟩ := nonempty_algEquiv_functionField_of_iso (pullback.snd c b)
    (pullback.snd C₀.base a) hcart.isoPullback hcart.isoPullback_hom_snd
  exact congrArg (fun n : ℕ => 2 * n)
    ((geometricGenus_eq_genusFF_baseChange E c L).trans (genusFF_eq_of_algEquiv φ)).symm

end AnabelianGeometry.WeightFiltration
