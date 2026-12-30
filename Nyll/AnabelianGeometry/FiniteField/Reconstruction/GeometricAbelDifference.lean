/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalBoundaryOpen
public import Nyll.JacobianVarieties.Generalized.ModulusAbelDifferenceBaseChange
public import Nyll.JacobianVarieties.Generalized.ModulusAbelGroupScalarExtension
public import Nyll.JacobianVarieties.Generalized.ModulusAbelUniquenessScheme
public import Nyll.JacobianVarieties.Generalized.ModulusComplementNonempty
public import Nyll.JacobianVarieties.Generalized.RawClassPointScalarExtension

/-! # Generation of the geometric generalized Jacobian by actual open point differences -/

public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.GeneralizedJacobian

variable {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (.of K))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of K))))
  (L : Type u) [Field L] [Algebra K L]

local notation "cL" => baseChange K c L
local notation "DL" => D.changeBaseOfIdentity (specMap K L)
local notation "UL" => Over.mk (Scheme.Opens.ι (modulusComplement (modulusCurveMap DL)) ≫ cL)
local notation "S" => Over.mk (specMap K L)
local notation "T" => Over.mk (𝟙 (Spec (CommRingCat.of L)))
local notation "U" => Over.mk (Scheme.Opens.ι (modulusComplement (modulusCurveMap D)) ≫ c)
local notation "J" => CommGrp.X (groupScheme c D)

/-- The scalar comparison preserves the Abel difference with both arguments
over the extension field. Neither point has to descend to the ground field. -/
theorem groupScalarExtensionPointEquiv_modulusAbelDifferencePoint
    {V : Over (Spec (.of L))} (P Q : V ⟶ UL) :
    groupScalarExtensionPointEquiv c D L V (modulusAbelDifferencePoint cL DL P Q) =
      modulusAbelDifferencePoint c D (divisorScalarExtensionPoint c D L P)
        (divisorScalarExtensionPoint c D L Q) := by
  let z := modulusAbelDifferenceClass cL DL P Q
  refine (groupScalarExtensionPointEquiv_raw c D V z).trans
    (congrArg (pointOfRawClass c D) ?_)
  apply Subtype.ext
  change divisorScalarExtensionClassesEquiv c D L V.hom
      (modulusAbelPointClass cL (modulusCurveMap DL) P /
        modulusAbelPointClass cL (modulusCurveMap DL) Q) = _
  exact (map_div (divisorScalarExtensionClassesEquiv c D L V.hom)
    (modulusAbelPointClass cL (modulusCurveMap DL) P)
    (modulusAbelPointClass cL (modulusCurveMap DL) Q)).trans
      (congrArg₂ (· / ·) (divisorScalarExtensionClassesEquiv_abelPoint c D L P)
        (divisorScalarExtensionClassesEquiv_abelPoint c D L Q))

/-- Two abstract group homomorphisms on the geometric Jacobian coincide when
they agree on the differences of geometric points of the modulus complement. -/
theorem geometricAbelDifference_hom_ext [IsAlgClosed L] {G : Type*} [CommGroup G]
    (φ ψ : (S ⟶ J) →* G)
    (heq : ∀ P Q : S ⟶ U,
      φ (modulusAbelDifferencePoint c D P Q) = ψ (modulusAbelDifferencePoint c D P Q)) :
    φ = ψ := by
  let V := (Over.map (specMap K L)).obj T
  let a : S ≅ V := Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (𝟙 _ ≫ specMap K L) = specMap K L
    exact (Category.id_comp _).trans (Category.id_comp _))
  let q : (V ⟶ J) ≃* (S ⟶ J) :=
    { toFun := fun x => a.hom ≫ x
      invFun := fun x => a.inv ≫ x
      left_inv := fun x => a.inv_hom_id_assoc x
      right_inv := fun x => a.hom_inv_id_assoc x
      map_mul' := fun x y => MonObj.comp_mul a.hom x y }
  let e := (groupScalarExtensionPointEquiv c D L T).trans q
  let p (x : T ⟶ UL) := a.hom ≫ divisorScalarExtensionPoint c D L x
  have hd (x y : T ⟶ UL) : e (modulusAbelDifferencePoint cL DL x y) =
      modulusAbelDifferencePoint c D (p x) (p y) :=
    (congrArg q (groupScalarExtensionPointEquiv_modulusAbelDifferencePoint c D L x y)).trans
      (modulusAbelDifferencePoint_comp c D a.hom _ _)
  obtain ⟨ε⟩ := modulusComplement_point cL DL
  have h := modulusAbel_points_addHom_ext_of_isAlgClosed cL DL ε
    (φ.comp e.toMonoidHom).toAdditive (ψ.comp e.toMonoidHom).toAdditive (fun x => by
      change Additive.ofMul (φ (e (x ≫ modulusAbelMap cL DL ε))) =
        Additive.ofMul (ψ (e (x ≫ modulusAbelMap cL DL ε)))
      rw [← modulusAbelDifferencePoint_eq_modulusAbelMap, hd]
      exact congrArg Additive.ofMul (heq (p x) (p ε)))
  apply MonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  exact congrArg Additive.toMul (DFunLike.congr_fun h (Additive.ofMul y))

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

/-- The actual complement map is surjective on points over every test.
The inverse lift uses the equality of the two open images. -/
theorem tameBoundaryComplementHom_surjective (V : Over (Spec (.of k))) :
    Function.Surjective (fun P : V ⟶ Over.mk (j ≫ c) =>
      P ≫ tameBoundaryComplementHom c j D hD) := by
  let i := (modulusComplement (modulusCurveMap D)).ι
  let a := tameBoundaryComplementHom c j D hD
  let r := IsOpenImmersion.lift j i (tameBoundaryComplement_range c j D hD).le
  have hr : r ≫ j = i := IsOpenImmersion.lift_fac _ _ _
  let b : Over.mk (i ≫ c) ⟶ Over.mk (j ≫ c) := Over.homMk r
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) hr))
  have hba : b ≫ a = 𝟙 _ := by
    apply Over.OverMorphism.ext
    apply (cancel_mono i).mp
    change (r ≫ a.left) ≫ i = 𝟙 _ ≫ i
    rw [Category.assoc, Category.id_comp]
    exact (congrArg (r ≫ ·) (tameBoundaryComplementHom_comp c j D hD)).trans hr
  intro P
  exact ⟨P ≫ b, (Category.assoc P b a).trans
    ((congrArg (P ≫ ·) hba).trans (Category.comp_id _))⟩

end EtaleFundamentalGroups.Tame
