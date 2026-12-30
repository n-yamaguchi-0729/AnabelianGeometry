/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelDifference
public import Nyll.JacobianVarieties.Generalized.ModulusDivisorScalarPoints

/-! # The original geometric points as rational points of the geometric model -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.GeneralizedJacobian

variable {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (.of K))
  {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of K))))
  (L : Type u) [Field L] [Algebra K L]

local notation "cL" => baseChange K c L
local notation "DL" => D.changeBaseOfIdentity (specMap K L)
local notation "UL" => Over.mk (Scheme.Opens.ι (modulusComplement (modulusCurveMap DL)) ≫ cL)
local notation "S" => Over.mk (specMap K L)
local notation "T" => Over.mk (𝟙 (Spec (CommRingCat.of L)))
local notation "U" => Over.mk (Scheme.Opens.ι (modulusComplement (modulusCurveMap D)) ≫ c)

/-- The extension-field test and its expression as a mapped identity test. -/
def geometricScalarTestIso : S ≅ (Over.map (specMap K L)).obj T :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (𝟙 _ ≫ specMap K L) = specMap K L
    exact (Category.id_comp _).trans (Category.id_comp _))

/-- The actual complement of the extended divisor parametrizes the
extension-field points of the original complement. -/
def geometricScalarComplementEquiv : (T ⟶ UL) ≃ (S ⟶ U) := by
  let a := geometricScalarTestIso (K := K) L
  refine
    { toFun := fun x => a.hom ≫ divisorScalarExtensionPoint c D L x
      invFun := fun x => divisorScalarExtensionPointLift c D L (a.inv ≫ x)
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    change divisorScalarExtensionPointLift c D L
      (a.inv ≫ a.hom ≫ divisorScalarExtensionPoint c D L x) = x
    rw [a.inv_hom_id_assoc, divisorScalarExtensionPointLift_point]
  · intro x
    change a.hom ≫ divisorScalarExtensionPoint c D L
      (divisorScalarExtensionPointLift c D L (a.inv ≫ x)) = x
    rw [divisorScalarExtensionPoint_lift, a.hom_inv_id_assoc]

variable [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

local notation "J" => CommGrp.X (groupScheme c D)
local notation "JL" => CommGrp.X (groupScheme cL DL)

/-- The group of rational points over the extended curve equals the group
of extension-field points of the original generalized Jacobian. -/
def geometricScalarJacobianEquiv : (T ⟶ JL) ≃* (S ⟶ J) := by
  let a := geometricScalarTestIso (K := K) L
  let q : ((Over.map (specMap K L)).obj T ⟶ J) ≃* (S ⟶ J) :=
    { toFun := fun x => a.hom ≫ x
      invFun := fun x => a.inv ≫ x
      left_inv := fun x => a.inv_hom_id_assoc x
      right_inv := fun x => a.hom_inv_id_assoc x
      map_mul' := fun x y => MonObj.comp_mul a.hom x y }
  exact (groupScalarExtensionPointEquiv c D L T).trans q

/-- The two scalar identifications agree on all Abel differences. -/
theorem geometricScalarJacobianEquiv_abelDifference (x y : T ⟶ UL) :
    geometricScalarJacobianEquiv c D L (modulusAbelDifferencePoint cL DL x y) =
      modulusAbelDifferencePoint c D (geometricScalarComplementEquiv c D L x)
        (geometricScalarComplementEquiv c D L y) := by
  let a := geometricScalarTestIso (K := K) L
  exact (congrArg (fun z => a.hom ≫ z)
    (groupScalarExtensionPointEquiv_modulusAbelDifferencePoint c D L x y)).trans
    (modulusAbelDifferencePoint_comp c D a.hom _ _)

end AlgebraicGeometry.GeneralizedJacobian

namespace EtaleFundamentalGroups.Tame

open AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian

attribute [local instance] Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]
  {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
  (hD : let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    (boundaryCurveModel c j).functionFieldModulus D = Inertia.openSourceBoundaryModulus c j)

local notation "U" => Over.mk (Scheme.Opens.ι (modulusComplement (modulusCurveMap D)) ≫ c)
local notation "O" => Over.mk (j ≫ c)
local notation "i₀" => tameBoundaryComplementHom c j D hD

/-- On every test the original open curve is the full Cartier complement. -/
def tameBoundaryComplementEquiv (V : Over (Spec (.of k))) : (V ⟶ O) ≃ (V ⟶ U) := by
  refine Equiv.ofBijective (fun x => x ≫ i₀)
    ⟨?_, tameBoundaryComplementHom_surjective c j D hD V⟩
  intro x y h
  apply Over.OverMorphism.ext
  apply (cancel_mono j).mp
  let i := (modulusComplement (modulusCurveMap D)).ι
  let a := i₀
  have he : (x.left ≫ a.left) ≫ i = (y.left ≫ a.left) ≫ i :=
    congrArg (fun z : V ⟶ U => z.left ≫ i) h
  rw [Category.assoc, Category.assoc] at he
  exact (congrArg (x.left ≫ ·) (tameBoundaryComplementHom_comp c j D hD)).symm.trans
    (he.trans (congrArg (y.left ≫ ·) (tameBoundaryComplementHom_comp c j D hD)))

variable (L : Type u) [Field L] [Algebra k L]

local notation "cL" => baseChange k c L
local notation "DL" => D.changeBaseOfIdentity (specMap k L)
local notation "UL" => Over.mk (Scheme.Opens.ι (modulusComplement (modulusCurveMap DL)) ≫ cL)
local notation "S" => Over.mk (specMap k L)
local notation "T" => Over.mk (𝟙 (Spec (CommRingCat.of L)))

/-- The original open points become precisely the rational points of
the geometric model away from the scalar-extended divisor. -/
def geometricOpenPointEquiv : (S ⟶ O) ≃ (T ⟶ UL) :=
  (tameBoundaryComplementEquiv c j D hD S).trans (geometricScalarComplementEquiv c D L).symm

/-- Forgetting the scalar extension returns the original open embedding. -/
theorem geometricOpenPointEquiv_projection (x : S ⟶ O) :
    geometricScalarComplementEquiv c D L (geometricOpenPointEquiv c j D hD L x) = x ≫ i₀ :=
  (geometricScalarComplementEquiv c D L).apply_symm_apply _

variable [GeometricallyIntegral c]

/-- The actual Abel differences in the marked diagram are the Abel
differences on the geometric model under the scalar comparison. -/
theorem geometricOpenPointEquiv_abelDifference (x y : S ⟶ O) :
    geometricScalarJacobianEquiv c D L
        (modulusAbelDifferencePoint cL DL (geometricOpenPointEquiv c j D hD L x)
          (geometricOpenPointEquiv c j D hD L y)) =
      modulusAbelDifferencePoint c D (x ≫ i₀) (y ≫ i₀) := by
  rw [geometricScalarJacobianEquiv_abelDifference, geometricOpenPointEquiv_projection,
    geometricOpenPointEquiv_projection]

end EtaleFundamentalGroups.Tame
