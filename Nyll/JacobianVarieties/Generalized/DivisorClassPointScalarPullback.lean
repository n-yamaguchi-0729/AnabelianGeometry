/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantFieldDegreeFormula
public import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.LinearIndependentAlgebraMap
public import Nyll.AlgebraicCurves.Models.ConstantExtension.ModelExtension
public import Nyll.AlgebraicCurves.Models.Points.AlgEquivPointPlaceCompHomEqAlgAutSmulPointPlace
public import Nyll.AlgebraicCurves.Models.FunctionFields.FieldReparametrization
public import Nyll.JacobianVarieties.Generalized.FiniteFieldDivisorClassPoints
public import Nyll.JacobianVarieties.Generalized.ModulusGroundScalarPullback
public import Nyll.JacobianVarieties.Generalized.RigidifiedDivisorConstantPullback

/-! # Scalar extension of generalized Jacobian points from divisors -/

@[expose] public section

noncomputable section

universe u v w

open AlgebraicGeometry AlgebraicGeometry.GeneralizedJacobian
open AlgebraicGeometry.GeneralizedJacobian.RigidifiedLineBundle
open AlgebraicGeometry.SmoothProperCurve CategoryTheory CategoryTheory.Limits Opposite
open TopologicalSpace
open scoped CategoryTheory.MonObj
open AlgebraicCurves.Models.Proofs
open CurveModel_exists_algEquiv_pointEquivPlace_comp_hom_eq_ofAlgAut_smul_pointEquivPlace
open AlgebraicCurve.CurveModel.ModelIndepSol
open AlgebraicCurves.FunctionFields.Proofs
open LinearIndependent_algebraMap_of_constantsAreBase_of_isAlgebraic

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
attribute [local instance] filteredCommGrpHasColimitsOfShape

/-- Pullback along a dominant morphism agrees with the usual function-field map. -/
theorem functionFieldPull_eq_of_denseRange
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {f g : Y ⟶ X} (hfg : g = f) (hf : DenseRange f)
    (h : g (genericPoint Y) ⤳ genericPoint X) :
    (FunctionFieldPull.pull g h).hom = f.functionFieldMap hf := by
  subst g
  have hη : genericPoint X = f (genericPoint Y) := (f.map_genericPoint_of_denseRange hf).symm
  have h_eq {x y : X} (he : x = y) :
      eqToHom (congrArg (fun z => X.presheaf.stalk z) he) =
        X.presheaf.stalkSpecializes (specializes_of_eq he.symm) := by
    subst y
    simp only [eqToHom_refl, TopCat.Presheaf.stalkSpecializes_refl]
  unfold FunctionFieldPull.pull Scheme.Hom.functionFieldMap
  rw [h_eq hη]

/-- Under a finite constant extension, matching Cartier ideals have
the same modulus multiplicity at a place and its restriction. -/
theorem functionFieldModulus_apply_of_constantPullback
    {K L : Type u} [Field K] [Field L] {F : Type v} {G : Type w}
    [Field F] [Field G] [Algebra K L] [Algebra K F] [Algebra L G] [Algebra K G]
    [Algebra F G] [IsScalarTower K L G] [IsScalarTower K F G]
    [Algebra.IsIntegral F G] [Algebra.IsSeparable K L] [HasPrincipalDivisors L G]
    (M : CurveModel K F) (N : CurveModel L G)
    [GeometricallyIntegral M.toBase] [GeometricallyIntegral N.toBase]
    (f : N.C ⟶ M.C) [IsIntegralHom f] [FormallyUnramified f] [LocallyOfFiniteType f]
    (hf : DenseRange f)
    (hfield : ∀ x : F, N.ffEquiv (algebraMap F G x) = f.functionFieldMap hf (M.ffEquiv x))
    (hgen : Algebra.adjoin F (Set.range (algebraMap L G)) = ⊤)
    {d e : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of K))))
    (D' : RelEffCartierDiv N.toBase e (𝟙 (Spec (.of L))))
    (hId : modulusCurveIdeal D' = (modulusCurveIdeal D).comap f) (q : Place L G) :
    N.functionFieldModulus D' q = M.functionFieldModulus D (q.restrictConstants F) := by
  let I := modulusCurveIdeal D
  have hmap : (I.comap f).IsInvertible := hId ▸ modulusCurveIdeal_isInvertible D'
  have h (J : N.C.IdealSheafData) (hJ : J.IsInvertible) (hEq : J = I.comap f) :
      N.cartierModulus J hJ = N.cartierModulus (I.comap f) hmap := by
    subst J
    rfl
  have h₁ : N.functionFieldModulus D' = N.cartierModulus (I.comap f) hmap :=
    h _ _ hId
  have heq := M.cartierModulus_toDivisor_comap_of_constantExtension N f hf hfield hgen
    I (modulusCurveIdeal_isInvertible D) hmap
  have hh := congrArg (fun z : Divisor L G => z q) ((congrArg Modulus.toDivisor h₁).trans heq)
  rw [Modulus.toDivisor_apply, Divisor.pullbackConstants_apply, Modulus.toDivisor_apply,
    Place.ramificationIndex_forgetConstants_eq_one_of_adjoin_range_eq_top hgen,
    Nat.cast_one, one_mul] at hh
  exact_mod_cast hh

variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    (M : CurveModel K F) [GeometricallyIntegral M.toBase]
    {d : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of K))))

/-- The generalized Jacobian point given by an actual full-modulus degree-zero
divisor class, over the original coefficient field. -/
def divisorClassPoint (x : (M.functionFieldModulus D).ClassGroupZero) :
    Over.mk (𝟙 (Spec (.of K))) ⟶ (groupScheme M.toBase D).X :=
  let T := Over.mk (𝟙 (Spec (.of K)))
  let J := Scheme.fppfTopology.over (Spec (.of K))
  let P := modulusPicardZeroGroupPresheaf M.toBase (modulusCurveMap D)
  (pointEquiv M.toBase D T).symm
    (((toSheafify J P).app (op T)).hom (Additive.toMul (M.divisorClassPicardZeroEquiv D x)))

/-- The rational point of the generalized Jacobian defined by the Abel divisor
is the value of the actual Abel–Jacobi morphism. -/
theorem divisorClassPoint_abel
    (ε x : Over.mk (𝟙 (Spec (.of K))) ⟶
      Over.mk ((modulusComplement (modulusCurveMap D)).ι ≫ M.toBase)) :
    M.divisorClassPoint D
      ((M.functionFieldModulus D).classAbel (M.modulusPlace D ε)
        (M.functionFieldModulus_modulusPlace_eq_zero D ε) (M.modulusPlace_deg_eq_one D ε)
        (M.modulusPlace D x)) = x ≫ modulusAbelMap M.toBase D ε := by
  let T := Over.mk (𝟙 (Spec (.of K)))
  let J := Scheme.fppfTopology.over (Spec (.of K))
  let P := modulusPicardZeroGroupPresheaf M.toBase (modulusCurveMap D)
  apply (pointEquiv M.toBase D T).injective
  have h : pointEquiv M.toBase D T (x ≫ modulusAbelMap M.toBase D ε) =
      modulusAbelZeroSheafClass M.toBase D ε x := by
    have heq : pointEquiv M.toBase D T (x ≫ modulusAbelMap M.toBase D ε) =
        (groupRepresentable M.toBase D).homEquiv (x ≫ modulusAbelMap M.toBase D ε) := by
      cases d <;> rfl
    exact heq.trans (modulusAbelMap_classifies M.toBase D ε x)
  rw [h]
  change pointEquiv M.toBase D T ((pointEquiv M.toBase D T).symm
    (((toSheafify J P).app (op T)).hom (Additive.toMul (M.divisorClassPicardZeroEquiv D _)))) = _
  refine (MulEquiv.apply_symm_apply _ _).trans ?_
  exact congrArg
    (fun z : modulusPicardZeroSubgroup M.toBase (modulusCurveMap D) T =>
      ((toSheafify J P).app (op T)).hom z)
    (M.divisorClassPicardZeroEquiv_abel D ε x)

private theorem divisorClassPicardZeroEquiv_mkZero_val
    (E : (M.functionFieldModulus D).divAwayZero) :
    (Additive.toMul
      (M.divisorClassPicardZeroEquiv D ((M.functionFieldModulus D).mkZero E))).val =
      closedModulusIdentityClassesEquiv M.toBase (modulusCurveMap D)
        (Additive.toMul (M.rigidifiedDivisorHom (modulusCurveIdeal D)
          (modulusCurveIdeal_isInvertible D) E.val)) := rfl

/-- Over finite constants the divisor class point is given by the finite-field
point equivalence. -/
theorem divisorClassPoint_eq_equivOfFiniteConstants
    [Finite K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (hfg : ∃ t : F, Transcendental K t ∧
      FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F)
    (hC : ConstantsAreBase K F) (x : (M.functionFieldModulus D).ClassGroupZero) :
    M.divisorClassPoint D x =
      Additive.toMul (M.divisorClassPointEquivOfFiniteConstants hfg hC D x) := rfl

section ConstantExtension

variable [PerfectField K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    {L : Type u} [Field L] [PerfectField L] [Algebra K L] [Module.Finite K L]
    {G : Type w} [Field G] [Algebra L G]

local notation "s" => specMap K L
local notation "Xₗ" => pullback M.toBase s
local notation "cL" => baseChange K M.toBase L
local notation "DL" => D.changeBaseOfIdentity s

/-- Scalar extension of the generalized Jacobian point of a divisor class is
the point of the constant-field conorm. The field coordinate of the extended
curve can be any specified presentation of its function field. -/
theorem divisorClassPoint_constantPullback
    (hC : ConstantsAreBase K F) (E : (M.functionFieldModulus D).divAwayZero) :
    let _ : Algebra L (Xₗ : Scheme).functionField := (baseToFunctionField cL).toAlgebra
    ∀ eF : (Xₗ : Scheme).functionField ≃ₐ[L] G,
    let N := (ofSmoothProperCurve cL).reparametrizeField eF
    let _ : GeometricallyIntegral N.toBase := inferInstanceAs (GeometricallyIntegral cL)
    let _ : Algebra F G := M.constantModelAlgebra N (Iso.refl _)
    let _ : Algebra K G := ((algebraMap L G).comp (algebraMap K L)).toAlgebra
    let _ : IsScalarTower K L G := IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsScalarTower K F G := M.constantModel_isScalarTower N (Iso.refl _) (Category.id_comp _)
    let hExt := M.constantModel_isIntegral_and_adjoin N (Iso.refl _) (Category.id_comp _)
    let _ : Algebra.IsIntegral F G := hExt.1
    let _ : HasPrincipalDivisors L G :=
      (isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one
        N.toBase N.ffEquiv N.ffEquiv_algebraMap).toHasPrincipalDivisors
    let T := Over.mk (𝟙 (Spec (.of L)))
    let a : (Over.map s).obj T ⟶ Over.mk (𝟙 (Spec (.of K))) :=
      Over.homMk s ((Category.comp_id _).trans (Category.id_comp _).symm)
    ∃ E' : (N.functionFieldModulus DL).divAwayZero,
      E'.val = Divisor.pullbackConstants L G E.val ∧
        groupScalarExtensionPointEquiv M.toBase D L T
          (N.divisorClassPoint DL ((N.functionFieldModulus DL).mkZero E')) =
        a ≫ M.divisorClassPoint D ((M.functionFieldModulus D).mkZero E) := by
  intro baseAlg eF N geomN algF algK towerL towerF hExt hInt principal T a
  let f : N.C ⟶ M.C := pullback.fst M.toBase s
  have hs : IsFiniteEtale s := by
    change IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap K L)))
    rw [IsFiniteEtale.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finiteEtale_algebraMap_iff]
    let : Algebra.Etale K L :=
      ⟨.of_isSeparable K L, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
    constructor
  have hfEtale : IsFiniteEtale f := inferInstanceAs (IsFiniteEtale (pullback.fst M.toBase s))
  have hsSurj : Surjective s := ⟨Function.surjective_to_subsingleton s⟩
  have : IsIntegralHom f := inferInstanceAs (IsIntegralHom (pullback.fst M.toBase s))
  have hfSurj : Surjective f := inferInstanceAs (Surjective (pullback.fst M.toBase s))
  have hf : DenseRange f := f.surjective.denseRange
  have hfield (x : F) : N.ffEquiv (algebraMap F G x) = f.functionFieldMap hf (M.ffEquiv x) := by
    change N.ffEquiv (N.ffEquiv.symm
      ((FunctionFieldPull.pull (𝟙 N.C ≫ f)
        (N.constantProjection_generic M.toBase (Iso.refl _))) (M.ffEquiv x))) = _
    rw [N.ffEquiv.apply_symm_apply]
    exact congrArg (fun m : M.C.functionField →+* N.C.functionField => m (M.ffEquiv x))
      (functionFieldPull_eq_of_denseRange (Category.id_comp f) hf _)
  let I := modulusCurveIdeal D
  let I' := modulusCurveIdeal DL
  have hI : I.IsInvertible := modulusCurveIdeal_isInvertible D
  have hI' : I'.IsInvertible := modulusCurveIdeal_isInvertible DL
  have hId : I' = I.comap f := modulusCurveIdeal_changeBaseOfIdentity M.toBase D
  have hmod := M.functionFieldModulus_apply_of_constantPullback N f hf hfield hExt.2 D DL hId
  have hCurve : IsCurveOver L G :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one N.toBase N.ffEquiv
      N.ffEquiv_algebraMap
  have hdegree : ConstantFieldDegreeFormula K L F G :=
    constantFieldDegreeFormula_of_isConstantFieldExtension_of_isCurveOver hExt.2
      (fun x hx => LdCab.mem_range_of_isAlgebraic hC x hx)
  let E' : (N.functionFieldModulus DL).divAwayZero :=
    ⟨Divisor.pullbackConstants L G E.val, (fun q hq => by
      rw [Divisor.pullbackConstants_apply, E.property.1 _ ?_, mul_zero]
      intro heq
      apply hq
      exact (hmod q).trans heq), Divisor.pullbackConstants_mem_degZero E.property.2⟩
  refine ⟨E', rfl, ?_⟩
  let z := Additive.toMul (M.rigidifiedDivisorHom I hI E.val)
  let z' := Additive.toMul (N.rigidifiedDivisorHom I' hI' E'.val)
  have hdata : ∃ g : I'.subscheme ⟶ I.subscheme,
      ∃ w : I'.subschemeι ≫ f = g ≫ I.subschemeι, classesPullback f g w z = z' := by
    have hg (J : N.C.IdealSheafData) (hJ : J.IsInvertible) (hh : J = I.comap f) :
        ∃ g : J.subscheme ⟶ I.subscheme, ∃ w : J.subschemeι ≫ f = g ≫ I.subschemeι,
          classesPullback f g w z = Additive.toMul (N.rigidifiedDivisorHom J hJ E'.val) := by
      subst J
      refine ⟨I.comapSubschemeTo f, (I.comapSubschemeTo_subschemeι f).symm, ?_⟩
      exact congrArg Additive.toMul
        (M.pullback_rigidifiedDivisorHom_of_constantExtension N f hf hfield hExt.2
          I hI hJ ⟨E.val, E.property.1⟩)
    exact hg _ _ hId
  obtain ⟨g, w, hw⟩ := hdata
  have hz : closedModulusIdentityClassesEquiv M.toBase (modulusCurveMap D) z ∈
      modulusPicardZeroSubgroup M.toBase (modulusCurveMap D) (Over.mk (𝟙 (Spec (.of K)))) := by
    rw [← M.divisorClassPicardZeroEquiv_mkZero_val D E]
    exact Subtype.property _
  have hz' : closedModulusIdentityClassesEquiv cL (modulusCurveMap DL) z' ∈
      modulusPicardZeroSubgroup cL (modulusCurveMap DL) T := by
    have hh := N.divisorClassPicardZeroEquiv_mkZero_val DL E'
    exact hh ▸ (Subtype.property
      (Additive.toMul (N.divisorClassPicardZeroEquiv DL ((N.functionFieldModulus DL).mkZero E'))))
  have hy : closedModulusIdentityClassesEquiv cL (modulusCurveMap DL)
      (classesPullback f g w z) ∈ modulusPicardZeroSubgroup cL (modulusCurveMap DL) T :=
    hw.symm ▸ hz'
  let S := modulusPicardZeroSubgroup cL (modulusCurveMap DL) T
  let y : S := ⟨closedModulusIdentityClassesEquiv cL (modulusCurveMap DL)
    (classesPullback f g w z), hy⟩
  let y' : S := ⟨closedModulusIdentityClassesEquiv cL (modulusCurveMap DL) z', hz'⟩
  let testSite := Scheme.fppfTopology.over (Spec (.of L))
  let P := modulusPicardZeroGroupPresheaf cL (modulusCurveMap DL)
  let compare (x : S) := groupScalarExtensionPointEquiv M.toBase D L T
    ((pointEquiv cL DL T).symm (((toSheafify testSite P).app (op T)).hom x))
  have hc : y = y' := Subtype.ext
    (congrArg (closedModulusIdentityClassesEquiv cL (modulusCurveMap DL)) hw)
  have h : compare y = a ≫ M.divisorClassPoint D ((M.functionFieldModulus D).mkZero E) :=
    groupScalarExtensionPointEquiv_closedModulusClasses M.toBase D g w z hz hy
  change compare y' = _
  exact (congrArg compare hc).symm.trans h

end ConstantExtension

end AlgebraicCurve.CurveModel
