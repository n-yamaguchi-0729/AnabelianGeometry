module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricPlaceRestriction

/-! # Rational lifts of places and the action on coefficients -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

section FixedOriginalGeometricRay

open AlgebraicCurve TopologicalSpace ProCGroups.ProC ProCGroups.Abelian

open AnabelianGeometry.ArithmeticIsomorphisms

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {C X : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c]
  (j : X ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  [IsIntegral (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme.{u})]
  (M : TameGenericMarking k κ (j ≫ c)) (sigma : Set ℕ)

local notation "Ω" => SeparableClosure X.functionField

local notation "Y" => (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)

local notation "WE" => CategoryTheory.Functor.obj
  (C := FiniteEtale (Spec (CommRingCat.of k))) (D := FiniteEtale X)
  (pullback (j ≫ c)) (originalConstantFieldCover k E)

local notation "ZE" => constantBaseChangeCompactification k E (j ≫ c)

local notation "KE" => Scheme.functionField ZE

local notation "cE" => constantBaseChangeCompactificationStructure k E c

local notation "jE" => constantBaseChangeOpen k E c j

local notation "x" => X.genericExtensionMorphism Ω

local notation "xE" => arithmeticConstantFieldLift k E κ (j ≫ c) x

local notation "π" => tameArithmeticProjection k κ c j x

local notation "G" => nativeConstantCoverFixingGroup k κ E

local notation "I" => constantCoverTameEquivArithmeticPreimage k κ E c j Ω

local notation "g" => originalGeometricConstantCoverLift k κ E (j ≫ c)

local notation "p" => Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c)

section FixedGeometricUnits

open AnabelianGeometry.WeightFiltration SchemeTheory FunctionField.RayClass

open EtaleFundamentalGroups.Inertia

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion
  normalizationCommAlgGaloisAction

variable [IsAlgClosed κ] [GeometricallyIntegral c]

local notation "L" => Scheme.functionField Y

local notation "cbar" => Limits.pullback.fst (Spec.algebraMap k κ) c

local notation "jbar" => coefficientModelMap (Spec.algebraMap k κ) c j

local notation "q" => (jbar) ≫ (cbar)

local notation "m" => openSourceBoundaryModulus cE jE

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension

private theorem functionFieldMap_of_coefficient_square
    {Z W : Scheme.{u}} [IsIntegral Z] [IsIntegral W] {f₁ f₂ : Z ⟶ W}
    (h₁ : DenseRange f₁) (h₂ : DenseRange f₂) (h : f₁ = f₂) :
    f₁.denseFieldMap h₁ = f₂.denseFieldMap h₂ := by
  subst f₂
  rfl

omit [IsSepClosed κ] [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C]
  [IsNormalIntegral C] [IsLocallyNoetherian X] [CompactSpace X] [QuasiSeparatedSpace X]
  [IsProper c] [GeometricallyConnected c] [IsAlgClosed κ] in
/-- The unique geometric point lying over an original rational place of
an actual finite constant cover. Its construction uses the original field
embedding, so it is a place of the fixed original geometric function field. -/
noncomputable def constantCoverRationalGeometricPlaceLift :
    have _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    {v : Place E KE // v.IsRational} → Place κ L := by
  intro finiteE coefficient v
  exact (constantCoverGeometricPlaceRestrict_fiber k κ E c j v.val).choose

omit [IsSepClosed κ] [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C]
  [IsNormalIntegral C] [IsLocallyNoetherian X] [CompactSpace X] [QuasiSeparatedSpace X]
  [IsProper c] [GeometricallyConnected c] [IsAlgClosed κ] in
/-- Restriction recovers the original rational place exactly. -/
theorem constantCoverRationalGeometricPlaceLift_restrict :
    have _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ v : {v : Place E KE // v.IsRational},
      constantCoverGeometricPlaceRestrict k κ E c j
        (constantCoverRationalGeometricPlaceLift k κ E c j v) = v.val := by
  intro finiteE coefficient v
  exact (constantCoverGeometricPlaceRestrict_fiber k κ E c j v.val).choose_spec.1

omit [IsSepClosed κ] [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C]
  [IsNormalIntegral C] [IsLocallyNoetherian X] [CompactSpace X] [QuasiSeparatedSpace X]
  [IsProper c] [GeometricallyConnected c] [IsAlgClosed κ] in
/-- A geometric place whose restriction is rational is that unique
geometric lift, with no chosen point or valuation-ring comparison remaining. -/
theorem constantCoverRationalGeometricPlaceLift_eq :
    have _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ (v : {v : Place E KE // v.IsRational}) (W : Place κ L),
      constantCoverGeometricPlaceRestrict k κ E c j W = v.val →
        constantCoverRationalGeometricPlaceLift k κ E c j v = W := by
  intro finiteE coefficient v W hW
  exact ((constantCoverGeometricPlaceRestrict_fiber k κ E c j v.val).choose_spec.2
    v.property W hW).symm

omit [IsSepClosed κ] [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C]
  [IsNormalIntegral C] [IsLocallyNoetherian X] [CompactSpace X] [QuasiSeparatedSpace X]
  [IsProper c] [GeometricallyConnected c] [IsAlgClosed κ] in
/-- Distinct original rational places have distinct geometric lifts. -/
theorem constantCoverRationalGeometricPlaceLift_injective :
    have _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    Function.Injective (constantCoverRationalGeometricPlaceLift k κ E c j) := by
  intro finiteE coefficient v w h
  apply Subtype.ext
  exact (constantCoverRationalGeometricPlaceLift_restrict k κ E c j v).symm.trans
    ((congrArg (constantCoverGeometricPlaceRestrict k κ E c j) h).trans
      (constantCoverRationalGeometricPlaceLift_restrict k κ E c j w))

omit [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosure E κ]
  [IsSepClosure E κ] [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X] [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] [IsAlgClosed κ] in
/-- The same coefficient square holds on the literal function fields,
with the native geometric embedding retained on both sides. -/
theorem constantCoverGeometricFunctionFieldMap_coefficientAction (γ : Gal(κ/k)) :
    have _ : Finite E := Module.finite_of_finite k
    (coefficientBaseChangeFunctionFieldEquiv k κ (j ≫ c) γ).toRingHom.comp
        (constantCoverGeometricFunctionFieldMap k κ E c j) =
      (constantCoverGeometricFunctionFieldMap k κ E c j).comp
        (coefficientBaseChangeFunctionFieldEquiv k E (j ≫ c)
          (γ.restrictNormal E)).toRingHom := by
  intro finiteE
  let θκ := (coefficientBaseChangeIso k κ (j ≫ c) γ).hom
  let θE := (coefficientBaseChangeIso k E (j ≫ c) (γ.restrictNormal E)).hom
  let hg := (originalGeometricConstantCoverLift_surjective k κ E (j ≫ c)).surj.denseRange
  let hdenseκ : DenseRange θκ := Scheme.Hom.denseRange_of_isOpenImmersion θκ
  let hdenseE : DenseRange θE := Scheme.Hom.denseRange_of_isOpenImmersion θE
  have hκ := functionFieldMap_comp_of_dense g hg θκ hdenseκ
  have hE := functionFieldMap_comp_of_dense θE hdenseE g hg
  change (θκ.denseFieldMap hdenseκ).comp ((g).denseFieldMap hg) =
    ((g).denseFieldMap hg).comp (θE.denseFieldMap hdenseE)
  have hsquare : θκ ≫ g = g ≫ θE :=
    originalGeometricConstantCoverLift_coefficientAction k κ E (j ≫ c) γ
  exact hκ.trans ((functionFieldMap_of_coefficient_square _ _ hsquare).trans hE.symm)

omit [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian X] [CompactSpace X]
  [QuasiSeparatedSpace X] [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] [IsAlgClosed κ] in
/-- Restriction of a geometric place commutes with the actual forward
coefficient action, including its inverse pullback convention. -/
theorem constantCoverGeometricPlaceRestrict_coefficientAction (γ : Gal(κ/k)) :
    have _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ W : Place κ L,
      constantCoverGeometricPlaceRestrict k κ E c j
          (coefficientBaseChangePlaceEquiv k κ (j ≫ c) γ (q)
            (originalGeometricOpen_structure k κ c j) W) =
        coefficientBaseChangePlaceEquiv k E (j ≫ c) (γ.restrictNormal E) (jE ≫ cE)
          (constantBaseChangeOpen_structure k E c j)
          (constantCoverGeometricPlaceRestrict k κ E c j W) := by
  intro finiteE coefficient W
  have : IrreducibleSpace Y := @irreducibleSpace_of_isIntegral Y inferInstance
  apply Place.ext
  have hgeom := coefficientBaseChangePlaceEquiv_toValuationSubring k κ (j ≫ c) γ q
    (originalGeometricOpen_structure k κ c j) W
  have hfinite := coefficientBaseChangePlaceEquiv_toValuationSubring k E (j ≫ c)
    (γ.restrictNormal E) (jE ≫ cE) (constantBaseChangeOpen_structure k E c j)
    (constantCoverGeometricPlaceRestrict k κ E c j W)
  rw [constantCoverGeometricPlaceRestrict_toValuationSubring, hgeom, hfinite,
    constantCoverGeometricPlaceRestrict_toValuationSubring]
  apply ValuationSubring.ext
  intro a
  change coefficientBaseChangeFunctionFieldEquiv k κ (j ≫ c) γ
      (constantCoverGeometricFunctionFieldMap k κ E c j a) ∈ W.toValuationSubring ↔
    constantCoverGeometricFunctionFieldMap k κ E c j
      (coefficientBaseChangeFunctionFieldEquiv k E (j ≫ c) (γ.restrictNormal E) a)
        ∈ W.toValuationSubring
  exact Iff.of_eq (congrArg (fun z : L => z ∈ W.toValuationSubring) (RingHom.congr_fun
    (constantCoverGeometricFunctionFieldMap_coefficientAction k κ E c j γ) a))

omit [IsSepClosed κ] [IsAlgClosure E κ] [IsSepClosure E κ] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X] [IsAlgClosed κ] in
/-- The unique geometric lift of an actual finite rational point respects
the original coefficient action. No geometric curve isomorphism is used. -/
theorem constantCoverRationalGeometricPlaceLift_coefficientAction (γ : Gal(κ/k)) :
    have _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ P : {P : Spec (.of E) ⟶ (WE).left // P ≫ (jE ≫ cE) = 𝟙 _},
      let v := Inertia.rationalPointEquivDegreeOneInteriorPlace cE jE P
      let w := Inertia.rationalPointEquivDegreeOneInteriorPlace cE jE
        (constantCoverCoefficientRationalPoint k κ E c j (γ.restrictNormal E) P)
      constantCoverRationalGeometricPlaceLift k κ E c j
          ⟨w.val, w.val.isRational_iff_deg_eq_one.mpr w.property.2⟩ =
        coefficientBaseChangePlaceEquiv k κ (j ≫ c) γ (q)
          (originalGeometricOpen_structure k κ c j)
          (constantCoverRationalGeometricPlaceLift k κ E c j
            ⟨v.val, v.val.isRational_iff_deg_eq_one.mpr v.property.2⟩) := by
  intro finiteE coefficient P v w
  apply constantCoverRationalGeometricPlaceLift_eq k κ E c j
  rw [constantCoverGeometricPlaceRestrict_coefficientAction,
    constantCoverRationalGeometricPlaceLift_restrict]
  exact (constantCoverCoefficientRationalPoint_place k κ E c j
    (γ.restrictNormal E) P).symm

end FixedGeometricUnits

end FixedOriginalGeometricRay

end EtaleFundamentalGroups.Tame
