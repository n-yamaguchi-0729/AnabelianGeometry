/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceFieldPresentation
public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameDivisorArtin
public import Nyll.JacobianVarieties.Generalized.FiniteFieldDivisorClassPoints
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.IEqProper

/-! # Generalized Jacobian points in the exact tame Artin row -/

@[expose] public section

noncomputable section

universe u

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.GeneralizedJacobian CategoryTheory CategoryTheory.Limits TopologicalSpace
open ClassFormation LocalClassFieldTheory ProCGroups.Abelian
open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion
  CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {k : Type u} [Field k] [Finite k] {C U : Scheme.{u}}
  [IsIntegral C] [IsIntegral U] [IsNormalIntegral U]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "m" => Inertia.openSourceBoundaryModulus c j
local notation "p" => (U.fromSpecStalk (genericPoint U) ≫ j)
local notation "hp" =>
  (Eq.trans (Category.assoc _ j c) (fromSpecStalk_genericPoint_comp_base (j ≫ c)))

/-- The compactification with the literal function field of its dense open. -/
abbrev boundaryCurveModel :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    CurveModel k F := by
  intro _
  exact CurveModel.ofGenericFieldSource c p hp

omit [Finite k] [IsNormalIntegral U] in
/-- The actual reduced tame boundary has a relative effective Cartier model. -/
theorem exists_relativeDivisor_of_tameBoundary :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∃ (d : ℕ) (D : RelEffCartierDiv c d (𝟙 (Spec (.of k)))),
      (boundaryCurveModel c j).functionFieldModulus D = m := by
  intro _
  let M := boundaryCurveModel c j
  let I : C.IdealSheafData := M.pointIdealProduct m
  have hI : I.IsInvertible := M.pointIdealProduct_isInvertible m
  let f := pullback.fst c (𝟙 (Spec (.of k)))
  have hfin : ((I.comap f).support : Set ↥(pullback c (𝟙 (Spec (.of k))))).Finite := by
    rw [Scheme.IdealSheafData.support_comap]
    exact Set.Finite.preimage f.isOpenEmbedding.injective.injOn (M.cartierSupport_finite I hI)
  obtain ⟨d, D, hD⟩ := RelEffCartierDiv.exists_I_eq_of_isProper_of_support_finite
    (𝟙 (Spec (.of k))) (I.comap f) hfin
  have he : modulusCurveIdeal D = I := by
    rw [modulusCurveIdeal_eq_comap, hD, ← Scheme.IdealSheafData.comap_comp,
      IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  refine ⟨d, D, ?_⟩
  have hEq (J : M.C.IdealSheafData) (hJ : J.IsInvertible) (h : J = I) :
      M.cartierModulus J hJ = M.cartierModulus I hI := by
    subst J
    rfl
  exact (hEq _ _ he).trans (M.cartierModulus_pointIdealProduct m)

variable [GeometricallyIntegral c]

/-- One relative Cartier presentation of the original reduced tame boundary. -/
def tameBoundaryRelativeDivisor :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    Σ d : ℕ, {D : RelEffCartierDiv c d (𝟙 (Spec (.of k))) //
      (boundaryCurveModel c j).functionFieldModulus D = m} := by
  intro _
  let h := exists_relativeDivisor_of_tameBoundary c j
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

/-- The kernel of the tame degree map is the group of rational points of the
actual generalized Jacobian of the reduced boundary. -/
def tameDegreeZeroGeneralizedJacobianEquiv :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    (Over.mk (𝟙 (Spec (.of k))) ⟶ (groupScheme c (tameBoundaryRelativeDivisor c j).2.val).X) ≃*
      (TopologicalAbelianization.lift (tameArithmeticDegree c j)).toMonoidHom.ker := by
  intro coefficient rational tower functionField principal
  let M := boundaryCurveModel c j
  let D := (tameBoundaryRelativeDivisor c j).2
  have hgeom : GeometricallyIntegral M.toBase := inferInstanceAs (GeometricallyIntegral c)
  have hcurve := CurveModel.genericFieldSource_isCurveOver c p hp
  have he := CurveModel.genericFieldSource_essFiniteType c p hp
  have hfg : ∃ x : F, Transcendental k x ∧
      FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F := by
    obtain ⟨x, hx, hd, -⟩ := isCurveOver_iff_exists_transcendental_finiteDimensional.mp hcurve
    exact ⟨x, hx, hd⟩
  have hC : ConstantsAreBase k F := by
    let Ω := AlgebraicClosure k
    obtain ⟨FΩ, _, _, _, _, MΩ, eΩ, heΩ⟩ :=
      SmoothProperCurve.exists_curveModel_iso_pullback_of_isAlgClosed k c Ω
        (SmoothProperCurve.specMap k Ω)
    exact M.constantsAreBase_of_constantModel MΩ eΩ heΩ
  let e := M.divisorClassPointEquivOfFiniteConstants hfg hC D.val
  have eD (A B : Modulus k F) (h : A = B) : A.ClassGroupZero ≃+ B.ClassGroupZero := by
    subst B
    exact AddEquiv.refl _
  exact (e.symm.trans (eD _ _ D.property)).toMultiplicative.trans
    (tameDegreeZeroDivisorArtinEquiv c j)

/-- The tame Artin map on generalized Jacobian points gives the exact row
with the original arithmetic degree homomorphism. -/
theorem tameGeneralizedJacobianArtin_exact :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    let presentation := CurveModel.genericFieldSourceRatFuncAlgebra c p hp
    let _ : Algebra (RatFunc k) F := presentation.val
    let _ : IsScalarTower k (RatFunc k) F := presentation.property.1
    let _ : FunctionField k F := presentation.property.2.1
    let _ : HasPrincipalDivisors k F := CurveModel.genericFieldSource_hasPrincipalDivisors c p hp
    let G := Over.mk (𝟙 (Spec (.of k))) ⟶ (groupScheme c (tameBoundaryRelativeDivisor c j).2.val).X
    let degree := (TopologicalAbelianization.lift (tameArithmeticDegree c j)).toMonoidHom
    ∃ a : G →* _, Function.Injective a ∧ Set.range a = {x | degree x = 1} ∧
      Function.Surjective degree := by
  intro coefficient presentation rational tower functionField principal G degree
  let e := tameDegreeZeroGeneralizedJacobianEquiv c j
  refine ⟨degree.ker.subtype.comp e.toMonoidHom, Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).property
    · intro h
      obtain ⟨y, hy⟩ := e.surjective ⟨x, h⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  · exact tameAbelianDegree_surjective c j

end EtaleFundamentalGroups.Tame
