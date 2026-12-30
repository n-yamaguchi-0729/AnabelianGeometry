/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalBoundaryJacobian
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalBoundaryOpen
public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameBoundaryJacobianAbel
public import Nyll.JacobianVarieties.Generalized.ModulusAbelDifferenceBaseChange

/-! # The Abel–Jacobi value on the original Jacobian over a finite coefficient field -/

public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.GeneralizedJacobian AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open NeronModelInfra
open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

attribute [local instance] originalJacobianNativeSmooth originalJacobianNativeGeometricallyIntegral
  GeometricallyIrreducible.geometricallyConnected Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
  [IsFiniteEtale (Spec.algebraMap k E)]
  {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  {d dE : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
  (DE : RelEffCartierDiv (constantBaseChangeCompactificationStructure k E c)
    dE (𝟙 (Spec (.of E))))

local notation "s" => Spec.algebraMap k E
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "ZE" => constantBaseChangeCompactification k E (j ≫ c)
local notation "e" => pullbackSymmetry s c
local notation "DL" => RelEffCartierDiv.changeBaseOfIdentity (Spec.algebraMap k E) D
local notation "PType" => {P : Spec (CommRingCat.of E) ⟶ ZE // P ≫ (jE ≫ cE) = 𝟙 _}
local notation "S" => Over.mk (Spec.algebraMap k E)

variable
  (hD : let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    (boundaryCurveModel c j).functionFieldModulus D = Inertia.openSourceBoundaryModulus c j)

omit [IsNormalIntegral X] [IsNormalIntegral U] [GeometricallyIntegral c]
  [GeometricallyConnected (j ≫ c)] in
/-- The original coefficient point is obtained by projecting the native open point. -/
def originalBoundaryPointOfConstantCover (P : PType) :
    S ⟶ Over.mk ((modulusComplement (modulusCurveMap D)).ι ≫ c) := by
  have h : P.val ≫ pullback.fst s (j ≫ c) = 𝟙 _ :=
    (congrArg (P.val ≫ ·) (constantBaseChangeOpen_structure k E c j).symm).trans P.property
  have w : (P.val ≫ pullback.snd s (j ≫ c)) ≫ (j ≫ c) = s :=
    (Category.assoc _ _ _).trans
      ((congrArg (P.val ≫ ·) pullback.condition.symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ s) h).trans (Category.id_comp s))))
  exact Over.homMk _ w ≫ tameBoundaryComplementHom c j D hD

omit [IsNormalIntegral X] [IsNormalIntegral U] [GeometricallyIntegral c]
  [GeometricallyConnected (j ≫ c)] in
/-- Project the given native point through the open immersion into the original compactification. -/
theorem originalBoundaryPointOfConstantCover_comp (P : PType) :
    (originalBoundaryPointOfConstantCover c j D hD P).left ≫
      (modulusComplement (modulusCurveMap D)).ι =
        P.val ≫ pullback.snd s (j ≫ c) ≫ j := by
  let f := P.val ≫ pullback.snd s (j ≫ c)
  let g := (tameBoundaryComplementHom c j D hD).left
  let i := (modulusComplement (modulusCurveMap D)).ι
  change (f ≫ g) ≫ i = _
  exact (Category.assoc f g i).trans
    ((congrArg (f ≫ ·) (tameBoundaryComplementHom_comp c j D hD)).trans
      (Category.assoc _ _ _))

section Comparison

local notation "T" => Over.mk (𝟙 (Spec (CommRingCat.of E)))
local notation "V" =>
  Over.mk (Scheme.Opens.ι (modulusComplement (modulusCurveMap D)) ≫ c)
local notation "VE" =>
  Over.mk (Scheme.Opens.ι (modulusComplement (modulusCurveMap DE)) ≫ cE)

omit [IsIntegral X] [IsNormalIntegral X] [IsIntegral U] [IsNormalIntegral U]
  [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)] in
/-- The finite-stage Jacobian comparison carries the actual native Abel map
to the point difference over the original coefficient test. -/
theorem constantCoverOriginalJacobianPointEquiv_abelDifference_of_projection
    (b : DE.I.subscheme ≅ (DL).I.subscheme)
    (w : modulusCurveMap DE ≫ (e).hom = b.hom ≫ modulusCurveMap DL)
    (P Q : T ⟶ VE) (P₀ Q₀ : S ⟶ V)
    (hP : P.left ≫ (modulusComplement (modulusCurveMap DE)).ι ≫ (e).hom ≫
      pullback.fst c s = P₀.left ≫ (modulusComplement (modulusCurveMap D)).ι)
    (hQ : Q.left ≫ (modulusComplement (modulusCurveMap DE)).ι ≫ (e).hom ≫
      pullback.fst c s = Q₀.left ≫ (modulusComplement (modulusCurveMap D)).ι) :
    constantCoverOriginalJacobianPointEquiv c D DE b w (P ≫ modulusAbelMap cE DE Q) =
      modulusAbelDifferencePoint c D P₀ Q₀ := by
  let he : (e).hom ≫ pullback.snd c s = cE := pullbackSymmetry_hom_comp_snd s c
  let z := modulusAbelDifferenceClass cE DE P Q
  have hz := originalCoefficientZeroClass_abelDifference c cE D DE e he b w P Q P₀ Q₀ hP hQ
  exact (congrArg (constantCoverOriginalJacobianPointEquiv c D DE b w)
    (modulusAbelDifferencePoint_eq_modulusAbelMap cE DE P Q).symm).trans
    ((constantCoverOriginalJacobianPointEquiv_pointOfRawClass c D DE b w z).trans
      (congrArg (pointOfRawClass c D) hz))

/-- The Abel difference of two actual points on the constant cover gives
the corresponding rigidified point difference in the original Jacobian. -/
theorem constantCoverOriginalJacobianPointEquiv_abelDifference
    (b : DE.I.subscheme ≅ (DL).I.subscheme)
    (w : modulusCurveMap DE ≫ (e).hom = b.hom ≫ modulusCurveMap DL)
    (hDE : let _ : Algebra E (Scheme.functionField ZE) := (baseToFunctionField (jE ≫ cE)).toAlgebra
      (boundaryCurveModel cE jE).functionFieldModulus DE =
        Inertia.openSourceBoundaryModulus cE jE)
    (P Q : PType) :
    let N (R : PType) := tameBoundaryComplementPoint cE jE DE R hDE
    constantCoverOriginalJacobianPointEquiv c D DE b w (N P ≫ modulusAbelMap cE DE (N Q)) =
      modulusAbelDifferencePoint c D (originalBoundaryPointOfConstantCover c j D hD P)
        (originalBoundaryPointOfConstantCover c j D hD Q) := by
  intro N
  have h (R : PType) :
      (N R).left ≫ (modulusComplement (modulusCurveMap DE)).ι ≫ (e).hom ≫ pullback.fst c s =
        (originalBoundaryPointOfConstantCover c j D hD R).left ≫
          (modulusComplement (modulusCurveMap D)).ι :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (e).hom ≫ pullback.fst c s)
        (tameBoundaryComplementPoint_comp cE jE DE R hDE)).trans
        ((congrArg ((R.val ≫ jE) ≫ ·) (pullbackSymmetry_hom_comp_fst s c)).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (R.val ≫ ·) (constantBaseChangeOpen_original k E c j)).trans
              (originalBoundaryPointOfConstantCover_comp c j D hD R).symm))))
  exact constantCoverOriginalJacobianPointEquiv_abelDifference_of_projection c D DE b w
    (N P) (N Q) _ _ (h P) (h Q)

end Comparison

end EtaleFundamentalGroups.Tame
