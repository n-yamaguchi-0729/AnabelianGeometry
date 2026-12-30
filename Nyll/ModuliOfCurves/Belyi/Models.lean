/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.Faithful
public import Nyll.ModuliOfCurves.GenusZero.ParameterRing
public import Nyll.ModuliOfCurves.Monodromy.Comparison
import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticNaturality

/-!
# Belyi faithfulness for any model of the normalized four-point chart
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open GenusZero Monodromy

universe u

variable (k L : Type u) [Field k] [Field L] [Algebra k L]

theorem parameter_eq :
    parameterSpectrum k = Over.mk (structureMap k) := by
  let b := CommRingCat.ofHom (res (Polynomial.X : Polynomial k))
  let c := CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)
  change Over.mk (Spec.map b ≫ Spec.map c) = Over.mk (Spec.map (c ≫ b))
  rw [Spec.map_comp]

/-- Change from the normalized chart to the single ring homomorphism
used in the calculation of the geometric kernel. -/
def chartIso : normalized (Spec (.of k)) (Fin 1) ≅ Over.mk (structureMap k) :=
  fourPointIso k ≪≫ eqToIso (parameter_eq k)

variable {X : Over (Spec (.of k))} (e : X ≅ Over.mk (structureMap k))

include e in
theorem affine_model : IsAffine X.left := by
  exact IsAffine.of_isIso (show X.left ⟶ Spec (.of (Base k)) from e.hom.left)

include e in
theorem connected_model :
    ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) X.hom) :=
  (compareFibers (Spec.map (CommRingCat.ofHom (algebraMap k L))) e).hom.homeomorph
    |>.connectedSpace_iff.mpr (geometric_connected (algebraMap k L))

variable [IsSepClosure k L] [IsAlgClosed L] [CharZero L] [Algebra.IsAlgebraic ℚ L]

private theorem model_centralizer :
    let j := e.inv.left
    let z := atTwo L ≫ projection (algebraMap k L)
    let D := (arithmeticFundamentalGroupHom k L X.hom (z ≫ j)).toMonoidHom.ker
    Subgroup.centralizer (D : Set _) ≤ D := by
  intro j z D
  have : ConnectedSpace (Over.mk (structureMap k)).left := line_connected k
  have : ConnectedSpace X.left := e.hom.left.homeomorph.connectedSpace_iff.mpr
    (line_connected k)
  have : (finiteEtaleBaseChange j).IsEquivalence :=
    isEquivalence_finiteEtaleBaseChange_of_isIso j
  have : (pullback j).IsEquivalence := by
    unfold AlgebraicGeometry.FiniteEtale.pullback
    infer_instance
  let E := fundamentalGroupEquivOfPullbackEquivalence j z
  refine centralizer_transport _ D E.toMulEquiv ?_ (centralizer_atTwo k L)
  intro g
  change arithmeticFundamentalGroupHom k L (structureMap k) z g = 1 ↔
    arithmeticFundamentalGroupHom k L X.hom (z ≫ j) (fundamentalGroupHom j z g) = 1
  rw [arithmeticFundamentalGroupHom_comp, show j ≫ X.hom = structureMap k from Over.w e.inv]

/-- Faithfulness in any model isomorphic over the field to the normalized
four-point scheme, at the point of that model originally supplied. -/
theorem fourPoint_injective (i : X ≅ normalized (Spec (.of k)) (Fin 1))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) X.hom) :
    let := affine_model k (i ≪≫ chartIso k)
    let := connected_model k L (i ≪≫ chartIso k)
    Function.Injective (geometricOuterAction k L X.left X.hom x) := by
  let e := i ≪≫ chartIso k
  let := affine_model k e
  let := connected_model k L e
  exact injective_of_centralizer X.hom _ (model_centralizer k L e) x

end Nyll.ModuliOfCurves.Belyi
