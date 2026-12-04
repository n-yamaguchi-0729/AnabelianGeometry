/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.DivisorZeroClassAbel
public import Nyll.JacobianVarieties.Generalized.RigidifiedEulerZeroComparison
public import Nyll.JacobianVarieties.Generalized.ModulusCurveIdeal
public import Nyll.JacobianVarieties.Generalized.ModulusClosedFieldPoints
public import Nyll.JacobianVarieties.Generalized.ModulusIdentityPointComparison
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AlgebraicCurves.Places.ValuationRings.IsRationalRangeStalkSectionEq

/-!
# Full-modulus degree-zero divisor classes are generalized Jacobian points

The comparison uses the actual Cartier ideal of the specified relative
modulus, its full valuation multiplicities, the proved principal kernel and
divisor representatives, and the constructed generalized Jacobian. All choices
of sections and a two-affine cover are supplied by the given curve geometry.
-/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.GeneralizedJacobian
open AlgebraicGeometry.GeneralizedJacobian.RigidifiedLineBundle
open scoped CategoryTheory.MonObj

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {K : Type u} [Field K]
  {F : Type v} [Field F] [Algebra K F]
  (M : CurveModel K F) [GeometricallyIntegral M.toBase]

/-- A two-affine cover defined over the original field. -/
def comparisonCover : M.C.TwoAffineOpenCover :=
  (SmoothProperCurve.exists_twoAffineOpenCover_of_field K M.toBase).some

variable {d : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (CommRingCat.of K))))

/-- The full function-field modulus of the given actual relative Cartier divisor. -/
def functionFieldModulus : Modulus K F :=
  M.cartierModulus (modulusCurveIdeal D) (modulusCurveIdeal_isInvertible D)

/-- On the original field, full-modulus degree-zero divisor classes are
precisely the actual geometric-fibre Picard-zero classes. -/
def divisorClassPicardZeroEquiv : (M.functionFieldModulus D).ClassGroupZero ≃+
    Additive (modulusPicardZeroSubgroup M.toBase (modulusCurveMap D)
      (Over.mk (𝟙 (Spec (.of K))))) :=
  (M.rigidifiedZeroClassEquiv (modulusCurveIdeal D) (modulusCurveIdeal_isInvertible D)
    (comparisonCover M)).trans
      (closedModulusEulerZeroEquiv M.toBase (modulusCurveMap D) (comparisonCover M))

section AlgebraicallyClosed

variable [IsAlgClosed K]

/-- The genuine degree-zero divisor class group with the full specified modulus
is canonically identified with points of the constructed generalized Jacobian.
No representability, divisor representative, principal kernel, or comparison
is supplied as an assumption. -/
def divisorClassPointEquiv : (M.functionFieldModulus D).ClassGroupZero ≃+
    Additive (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ (groupScheme M.toBase D).X) :=
  (M.divisorClassPicardZeroEquiv D).trans (rigidifiedZeroClassPointEquiv M.toBase D).toAdditive

/-- The constructed point is the point classifying the original full-modulus
rigidified bundle of the given degree-zero divisor. -/
theorem divisorClassPointEquiv_classifies
    (E : (M.functionFieldModulus D).divAwayZero) :
    (pointEquiv M.toBase D (Over.mk (𝟙 (Spec (CommRingCat.of K)))))
        (Additive.toMul (M.divisorClassPointEquiv D ((M.functionFieldModulus D).mkZero E))) =
      modulusPicardZeroFieldEquiv M.toBase (modulusCurveMap D)
        (Additive.toMul (closedModulusEulerZeroEquiv M.toBase (modulusCurveMap D)
          (comparisonCover M) (M.rigidifiedDivisorZeroHom (modulusCurveIdeal D)
            (modulusCurveIdeal_isInvertible D) (comparisonCover M) E))) := by
  change (pointEquiv M.toBase D (Over.mk (𝟙 (Spec (CommRingCat.of K)))))
    ((pointEquiv M.toBase D (Over.mk (𝟙 (Spec (CommRingCat.of K))))).symm _) = _
  exact (pointEquiv M.toBase D (Over.mk (𝟙 (Spec (CommRingCat.of K))))).apply_symm_apply _

end AlgebraicallyClosed

section RationalAbel

omit [GeometricallyIntegral M.toBase] in
/-- The closed center on the proper model of a rational point outside the modulus. -/
def modulusClosedPoint
    (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      Over.mk ((modulusComplement (modulusCurveMap D)).ι ≫ M.toBase)) :
    closedPoints M.C := by
  let p := modulusComplementSection M.toBase (modulusCurveMap D) ⟨x.left, Over.w x⟩
  have : IsClosedImmersion p.val := isClosedImmersion_of_comp_eq_id M.toBase p.val p.property
  refine ⟨p.val (IsLocalRing.closedPoint K), ?_⟩
  have hrange : Set.range p.val = {p.val (IsLocalRing.closedPoint K)} :=
    Set.range_eq_singleton (fun a => congrArg p.val (Subsingleton.elim a _))
  have hclosed := p.val.isClosedEmbedding.isClosed_range
  rwa [hrange] at hclosed

omit [GeometricallyIntegral M.toBase] in
/-- The place of an actual rational point of the modulus complement. -/
def modulusPlace
    (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      Over.mk ((modulusComplement (modulusCurveMap D)).ι ≫ M.toBase)) : Place K F :=
  M.placeEquiv (M.modulusClosedPoint D x)

omit [GeometricallyIntegral M.toBase] in
/-- A point of the actual open complement avoids the full function-field modulus. -/
theorem functionFieldModulus_modulusPlace_eq_zero
    (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      Over.mk ((modulusComplement (modulusCurveMap D)).ι ≫ M.toBase)) :
    M.functionFieldModulus D (M.modulusPlace D x) = 0 := by
  apply (M.cartierModulus_eq_zero_iff (modulusCurveIdeal D)
    (modulusCurveIdeal_isInvertible D) (M.modulusPlace D x)).mpr
  change (M.placeEquiv.symm (M.placeEquiv (M.modulusClosedPoint D x))).1 ∉ _
  rw [M.placeEquiv.symm_apply_apply]
  exact (x.left (IsLocalRing.closedPoint K)).property

omit [GeometricallyIntegral M.toBase] in
/-- The place of a rational interior point has residue degree one. -/
theorem modulusPlace_deg_eq_one
    (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      Over.mk ((modulusComplement (modulusCurveMap D)).ι ≫ M.toBase)) :
    (M.modulusPlace D x).deg = 1 := by
  let p := modulusComplementSection M.toBase (modulusCurveMap D) ⟨x.left, Over.w x⟩
  let _ : Algebra K M.C.functionField := M.functionFieldAlgebra
  let v := M.modulusPlace D x
  have hff : ∀ a : K, M.ffEquiv (algebraMap K F a) = algebraMap K M.C.functionField a :=
    M.ffEquiv_algebraMap
  rw [← Place.deg_congrRingEquiv M.ffEquiv hff v]
  apply (Place.isRational_iff_deg_eq_one _).mp
  apply Place.isRational_of_range_stalk_section_eq M.toBase p.val p.property
  rw [Place.congrRingEquiv_toValuationSubring]
  change _ = Subring.comap (M.ffEquiv.symm : M.C.functionField →+* F)
    v.toValuationSubring.toSubring
  have hplace : v = M.placeOfPoint (M.modulusClosedPoint D x) := rfl
  rw [hplace, ← M.range_stalk_eq (M.modulusClosedPoint D x)]
  ext a
  change (∃ s, algebraMap (M.C.presheaf.stalk (M.modulusClosedPoint D x).val)
    M.C.functionField s = a) ↔
      ∃ s, M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk (M.modulusClosedPoint D x).val)
        M.C.functionField s) = M.ffEquiv.symm a
  exact exists_congr (fun _ => M.ffEquiv.symm.injective.eq_iff.symm)

omit [GeometricallyIntegral M.toBase] in
private theorem pointBundle_class_comparison
    (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      Over.mk ((modulusComplement (modulusCurveMap D)).ι ≫ M.toBase)) :
    closedModulusIdentityClassesEquiv M.toBase (modulusCurveMap D)
      (classOf (M.rigidifiedPointBundle (modulusCurveIdeal D)
        (modulusCurveIdeal_isInvertible D) (M.modulusPlace D x)
        (M.functionFieldModulus_modulusPlace_eq_zero D x))) =
      classOf (modulusAbelBundleAt M.toBase (modulusCurveMap D) ⟨x.left, Over.w x⟩) := by
  let p : Spec (.of K) ⟶ M.C := x.left ≫ (modulusComplement (modulusCurveMap D)).ι
  have hc : M.placeEquiv.symm (M.modulusPlace D x) = M.modulusClosedPoint D x :=
    M.placeEquiv.symm_apply_apply _
  have hrange : Set.range p.base = {p.base (IsLocalRing.closedPoint K)} :=
    Set.range_eq_singleton (fun a => congrArg p.base (Subsingleton.elim a _))
  have hker : p.ker = Modulus.closedPointIdeal (M.modulusClosedPoint D x).1
      (M.modulusClosedPoint D x).2 := by
    rw [← Scheme.IdealSheafData.map_bot, ← Scheme.nilradical_eq_bot (X := Spec (.of K)),
      ← Scheme.IdealSheafData.vanishingIdeal_top, Scheme.IdealSheafData.map_vanishingIdeal]
    congr 1
    apply TopologicalSpace.Closeds.ext
    change closure (p.base '' (⊤ : TopologicalSpace.Closeds (Spec (.of K)))) = _
    rw [TopologicalSpace.Closeds.coe_top, Set.image_univ, hrange]
    exact (M.modulusClosedPoint D x).2.closure_eq
  have hq : Modulus.closedPointIdeal (M.placeEquiv.symm (M.modulusPlace D x)).1
      (M.placeEquiv.symm (M.modulusPlace D x)).2 = p.ker := by
    rw [hc, hker]
  have ha : ∀ y : (modulusCurveIdeal D).subscheme,
      (modulusCurveIdeal D).subschemeι.base y ∉ p.ker.support := by
    simpa only [hq] using M.closedPointIdeal_avoids_modulus (modulusCurveIdeal D)
      (modulusCurveIdeal_isInvertible D) (M.modulusPlace D x)
      (M.functionFieldModulus_modulusPlace_eq_zero D x)
  simpa only [rigidifiedPointBundle, hq] using
    closedModulusIdentityClassesEquiv_ofPoint M.toBase (modulusCurveMap D)
      ⟨x.left, Over.w x⟩ ha

private theorem abelZeroClass_val_ground
    (ε x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      Over.mk ((modulusComplement (modulusCurveMap D)).ι ≫ M.toBase)) :
    (modulusAbelZeroClass M.toBase (modulusCurveMap D) ε x).1 =
      classOf (modulusAbelBundleAt M.toBase (modulusCurveMap D) ⟨x.left, Over.w x⟩) /
        classOf (modulusAbelBundleAt M.toBase (modulusCurveMap D) ⟨ε.left, Over.w ε⟩) := by
  dsimp only [modulusAbelZeroClass]
  rw [modulusGroundClass_abel]
  have hconst : modulusConstantPoint M.toBase (modulusCurveMap D)
      ⟨ε.left, Over.w ε⟩ (Over.mk (𝟙 (Spec (CommRingCat.of K)))).hom =
        ⟨ε.left, Over.w ε⟩ :=
    Subtype.ext (Category.id_comp ε.left)
  rw [hconst]
  rfl

private theorem zeroClass_abel_comparison (𝒱 : M.C.TwoAffineOpenCover)
    (ε x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      Over.mk ((modulusComplement (modulusCurveMap D)).ι ≫ M.toBase)) :
    Additive.toMul (closedModulusEulerZeroEquiv M.toBase (modulusCurveMap D) 𝒱
      (M.rigidifiedZeroClassEquiv (modulusCurveIdeal D) (modulusCurveIdeal_isInvertible D) 𝒱
        ((M.functionFieldModulus D).classAbel (M.modulusPlace D ε)
          (M.functionFieldModulus_modulusPlace_eq_zero D ε)
          (M.modulusPlace_deg_eq_one D ε) (M.modulusPlace D x)))) =
      modulusAbelZeroClass M.toBase (modulusCurveMap D) ε x := by
  let I := modulusCurveIdeal D
  let hI := modulusCurveIdeal_isInvertible D
  let E := (M.functionFieldModulus D).classAbel (M.modulusPlace D ε)
    (M.functionFieldModulus_modulusPlace_eq_zero D ε)
    (M.modulusPlace_deg_eq_one D ε) (M.modulusPlace D x)
  apply Subtype.ext
  change closedModulusIdentityClassesEquiv M.toBase (modulusCurveMap D)
    (Additive.toMul (M.rigidifiedZeroClassEquiv I hI 𝒱 E).1) = _
  rw [abelZeroClass_val_ground M D ε x]
  have he := M.rigidifiedZeroClassEquiv_classAbel_of_degree_one I hI 𝒱
    (M.modulusPlace D ε) (M.modulusPlace D x)
    (M.functionFieldModulus_modulusPlace_eq_zero D ε)
    (M.functionFieldModulus_modulusPlace_eq_zero D x)
    (M.modulusPlace_deg_eq_one D ε) (M.modulusPlace_deg_eq_one D x)
  change (M.rigidifiedZeroClassEquiv I hI 𝒱 E).1 = _ at he
  rw [he]
  change closedModulusIdentityClassesEquiv M.toBase (modulusCurveMap D)
    (classOf (M.rigidifiedPointBundle I hI (M.modulusPlace D x)
        (M.functionFieldModulus_modulusPlace_eq_zero D x)) /
      classOf (M.rigidifiedPointBundle I hI (M.modulusPlace D ε)
        (M.functionFieldModulus_modulusPlace_eq_zero D ε))) = _
  rw [map_div, pointBundle_class_comparison M D x, pointBundle_class_comparison M D ε]

/-- The rational Abel class corresponds to the canonically rigidified point
difference in the ground-field Picard-zero group. -/
theorem divisorClassPicardZeroEquiv_abel
    (ε x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      Over.mk ((modulusComplement (modulusCurveMap D)).ι ≫ M.toBase)) :
    Additive.toMul (M.divisorClassPicardZeroEquiv D
      ((M.functionFieldModulus D).classAbel (M.modulusPlace D ε)
        (M.functionFieldModulus_modulusPlace_eq_zero D ε)
        (M.modulusPlace_deg_eq_one D ε) (M.modulusPlace D x))) =
      modulusAbelZeroClass M.toBase (modulusCurveMap D) ε x :=
  zeroClass_abel_comparison M D (comparisonCover M) ε x

end RationalAbel

variable [IsAlgClosed K]

/-- The genuine divisor comparison sends the full-modulus Abel class to the
value of the actual constructed Abel morphism. -/
theorem divisorClassPointEquiv_abel
    (ε x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      Over.mk ((modulusComplement (modulusCurveMap D)).ι ≫ M.toBase)) :
    M.divisorClassPointEquiv D
      ((M.functionFieldModulus D).classAbel (M.modulusPlace D ε)
        (M.functionFieldModulus_modulusPlace_eq_zero D ε)
        (M.place_deg_eq_one (M.modulusPlace D ε)) (M.modulusPlace D x)) =
      Additive.ofMul (x ≫ modulusAbelMap M.toBase D ε) := by
  change Additive.ofMul (rigidifiedZeroClassPointEquiv M.toBase D
    (Additive.toMul (closedModulusEulerZeroEquiv M.toBase (modulusCurveMap D)
      (comparisonCover M) (M.rigidifiedZeroClassEquiv (modulusCurveIdeal D)
        (modulusCurveIdeal_isInvertible D) (comparisonCover M) _)))) = _
  rw [zeroClass_abel_comparison M D (comparisonCover M) ε x,
    rigidifiedZeroClassPointEquiv_abel]

end AlgebraicCurve.CurveModel
