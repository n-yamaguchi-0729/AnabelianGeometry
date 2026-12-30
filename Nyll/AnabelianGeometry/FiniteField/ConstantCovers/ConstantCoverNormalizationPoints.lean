/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationDecomposition
public import Nyll.ProCGroups.FiniteGroups.Actions.KernelOrbitRestriction

/-!
# Actual first-cover points across a finite constant extension

The finite constant cover contains the original first-quotient kernel.
Consequently the common-source normalization isomorphism descends to a
bijection of the actual first-cover normalization point sets. It retains
the original representatives and actions, so equality proved after a finite
constant restriction returns to equality of the original first-cover points.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] genericCompositeQuasiCompact genericCompositeQuasiSeparated

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [GeometricallyConnected c]
  (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (x : κ), a σ x = (σ : Gal(κ/k)) x)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "W" => CategoryTheory.Functor.obj (pullback (j ≫ c)) (originalConstantFieldCover k E)
local notation "fE" => Limits.pullback.fst
  (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j ≫ c)
local notation "jE" => constantBaseChangeOpen k E c j

/-- The common original absolute-normalization point set gives an actual
bijection of first-cover points after finite constant restriction. -/
def constantCoverFirstNormalizationPointEquiv :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    FirstCoverNormalizationPoint j Ω π ≃ FirstCoverNormalizationPoint jE Ω
      (arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)) := by
  intro instFL instLΩ towerFLΩ instSep
  have : IsIntegral
      (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j ≫ c)) :=
    inferInstanceAs (IsIntegral (W).left)
  let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
  let q := firstNormalizationGaloisMap Ω π
  let qE := firstNormalizationGaloisMap (U := (W).left) Ω πE
  let i : Gal(Ω/(W).left.functionField) →* Gal(Ω/U.functionField) :=
    AlgEquiv.restrictScalarsHom U.functionField
  let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
  let ι := ((arithmeticPreimage (arithmeticFirstProjection π) G).toSubgroup.subtype).comp
    φ.toMonoidHom
  have hcomp (τ : Gal(Ω/(W).left.functionField)) : q (i τ) = ι (qE τ) :=
    (constantCoverGenericFirstQuotientEquiv_genericGalois k κ Ω (j ≫ c) E G hfix a ha τ).symm
  have hinj : Function.Injective ι := by
    intro x y h
    apply φ.injective
    exact Subtype.ext h
  have hker (σ : Gal(Ω/U.functionField)) (hσ : q σ = 1) :
      ∃ τ : Gal(Ω/(W).left.functionField), i τ = σ := by
    have hlabel : arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
        (absoluteGenericGaloisToFundamentalGroup U Ω σ) = 1 :=
      (congrArg (arithmeticFirstProjection π) hσ).trans (arithmeticFirstProjection π).map_one
    apply constantCover_genericGalois_lift_of_arithmetic_mem k κ Ω c j E σ
    rw [hlabel]
    exact E.fixingSubgroup.one_mem
  let eN := constantCoverAbsoluteNormalizationIso k κ Ω c j E
  let e : (U.genericExtensionMorphism Ω ≫ j).normalization ≃
      ((W).left.genericExtensionMorphism Ω ≫ jE).normalization :=
    { toFun := eN.hom
      invFun := eN.inv
      left_inv := fun z => congrArg (fun f => f z) eN.hom_inv_id
      right_inv := fun z => congrArg (fun f => f z) eN.inv_hom_id }
  let _ := openGenericNormalizationPointAction j Ω
  let _ := openGenericNormalizationPointAction jE Ω
  have he (τ : Gal(Ω/(W).left.functionField))
      (z : (U.genericExtensionMorphism Ω ≫ j).normalization) : e (i τ • z) = τ • e z :=
    constantCoverAbsoluteNormalizationIso_action k κ Ω c j E τ z
  exact kernelOrbitRestrictionEquiv q qE i ι hcomp hinj hker e he

omit [IsIntegral X] [IsNormalIntegral X] [GeometricallyConnected c] in
/-- The descended bijection retains the original common-source
normalization isomorphism on every representative. -/
theorem constantCoverFirstNormalizationPointEquiv_mk :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    ∀ z : (U.genericExtensionMorphism Ω ≫ j).normalization,
      constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha
          (firstCoverNormalizationPointMk j Ω π z) =
        firstCoverNormalizationPointMk jE Ω
          (arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω))
          ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z) := by
  intro instFL instLΩ towerFLΩ instSep z
  rfl

omit [IsIntegral X] [IsNormalIntegral X] [GeometricallyConnected c] in
/-- The actual point bijection intertwines the covering first quotient
with its original inclusion into the base first quotient. -/
theorem constantCoverFirstNormalizationPointEquiv_smul :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ : MulAction (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (FirstCoverNormalizationPoint jE Ω πE) :=
      firstCoverNormalizationPointAction (U := (W).left) jE Ω πE
    let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
    ∀ (γ : ArithmeticFirstQuotient πE.toMonoidHom.ker) (x : FirstCoverNormalizationPoint j Ω π),
      constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha
          ((φ γ : ArithmeticFirstQuotient (π).toMonoidHom.ker) • x) =
        γ • constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha x := by
  intro instFL instLΩ towerFLΩ instSep πE pointAction φ γ x
  obtain ⟨τ, rfl⟩ := firstNormalizationGaloisMap_surjective (U := (W).left) Ω πE γ
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  let e := constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha
  let eN := constantCoverAbsoluteNormalizationIso k κ Ω c j E
  let _ := openGenericNormalizationPointAction j Ω
  let _ := openGenericNormalizationPointAction jE Ω
  let σ : Gal(Ω/U.functionField) := τ.restrictScalars U.functionField
  let q := firstNormalizationGaloisMap (U := U) Ω π
  let qE := firstNormalizationGaloisMap (U := (W).left) Ω πE
  have hlabel : (φ (qE τ) : ArithmeticFirstQuotient (π).toMonoidHom.ker) = q σ :=
    constantCoverGenericFirstQuotientEquiv_genericGalois k κ Ω (j ≫ c) E G hfix a ha τ
  have hsource : q σ • firstCoverNormalizationPointMk j Ω π z =
      firstCoverNormalizationPointMk j Ω π (σ • z) :=
    firstCoverNormalizationPointAction_mk j Ω π σ z
  have htarget : pointAction.smul (qE τ)
      (firstCoverNormalizationPointMk jE Ω πE (eN.hom z)) =
      firstCoverNormalizationPointMk jE Ω πE (τ • eN.hom z) :=
    firstCoverNormalizationPointAction_mk (U := (W).left) jE Ω πE τ (eN.hom z)
  have he (w : (U.genericExtensionMorphism Ω ≫ j).normalization) :
      e (firstCoverNormalizationPointMk j Ω π w) =
        firstCoverNormalizationPointMk jE Ω πE (eN.hom w) :=
    constantCoverFirstNormalizationPointEquiv_mk k κ Ω c j E G hfix a ha w
  have haction : eN.hom (σ • z) = τ • eN.hom z :=
    constantCoverAbsoluteNormalizationIso_action k κ Ω c j E τ z
  exact (congrArg (fun γ : ArithmeticFirstQuotient (π).toMonoidHom.ker =>
    e (γ • firstCoverNormalizationPointMk j Ω π z)) hlabel).trans
      ((congrArg e hsource).trans ((he (σ • z)).trans
        ((congrArg (firstCoverNormalizationPointMk jE Ω πE) haction).trans
          (htarget.symm.trans (congrArg
            (fun w : FirstCoverNormalizationPoint jE Ω πE =>
              pointAction.smul (qE τ) w) (he z).symm)))))

end AnabelianGeometry.FiniteField.ArithmeticSection
