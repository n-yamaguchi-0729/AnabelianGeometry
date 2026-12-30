/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageMarkedCoordinates
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FullConstantStageComparison
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverArithmeticLifts
public import Nyll.SchemeTheory.FunctionFields.GeometricFullConstants
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Actual Galois coordinates and matching lifts for the constant stages

The arithmetic label of an original ambient automorphism is its literal
restriction to the constants. The actual degree stage is the compositum
with those finite constants, so its fixing subgroup is precisely the
inverse image of their fixing subgroup under that original label.

The resulting quotient equivalence identifies the actual finite-stage
Galois groups of the two original curves. Every corresponding pair has
ambient lifts with exactly equal original arithmetic labels. These lifts
supply the already proved native ray and place deck squares for descent;
no Galois-group correspondence or compatible lifting is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve FunctionField ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

section SingleCurve

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (f : U ⟶ Spec (.of k)) [GeometricallyConnected f] [GeometricallyIntegral f]

local notation "K" => U.functionField
local notation "p" => U.fromSpecStalk (genericPoint U)
local notation "π" => arithmeticFundamentalGroupHom k κ f (U.genericExtensionMorphism Ω)

/-- The actual arithmetic label on original ambient field automorphisms. -/
def constantStageAmbientArithmetic : Gal(Ω/K) →ₜ* Gal(κ/k) :=
  (π).comp (fieldSourceAbsoluteGaloisHom K Ω p)

local notation "ρ" => constantStageAmbientArithmetic k κ Ω f

omit [Finite k] [IsSepClosed κ] [GeometricallyIntegral f] in
/-- Every original constant label has an actual ambient field lift. -/
theorem constantStageAmbientArithmetic_surjective : Function.Surjective ρ :=
  (arithmeticFundamentalGroupHom_surjective k κ f (U.genericExtensionMorphism Ω)).comp
    (fieldSourceAbsoluteGaloisHom_surjective K Ω p)

omit [Finite k] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  [GeometricallyConnected f] [GeometricallyIntegral f] in
private theorem stageGenericBase :
    let : Algebra k K := f.functionFieldAlgebra
    let : Algebra k Ω :=
      ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    U.genericExtensionMorphism Ω ≫ f = ξ k Ω := by
  intro baseAlgebra closureAlgebra closureTower
  change (ξ K Ω ≫ p) ≫ f = _
  rw [Category.assoc, fromSpecStalk_genericPoint_comp_base f]
  change Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k K)) =
    Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  rw [← Spec.map_comp]
  rfl

variable (n : ℕ) [NeZero n]

local notation "E" =>
  (FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n))
local notation "L" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k K Ω n))
local notation "G" => constantDegreeOpenNormal k κ n

omit [IsNormalIntegral U] [IsLocallyNoetherian U] [GeometricallyConnected f] in
/-- The actual degree-stage fixing condition is the original arithmetic
fixing condition of the finite constants, proved on literal coefficients. -/
theorem constantStage_fixing_iff_arithmetic :
    let : Algebra k K := f.functionFieldAlgebra
    let : Algebra k Ω :=
      ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K],
    ∀ (σ : Gal(Ω/K)), σ ∈ (L).fixingSubgroup ↔ ρ σ ∈ (G).toSubgroup := by
  intro baseAlgebra closureAlgebra closureTower ratFuncAlgebra ratFuncTower functionField σ
  let a : κ →ₐ[k] Ω := IsSepClosed.lift
  let : Algebra κ Ω := a.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := IsScalarTower.of_algebraMap_eq' a.comp_algebraMap.symm
  have hstage : L = IntermediateField.adjoin K ((a.comp (E).val).fieldRange : Set Ω) := by
    rw [fullConstantDegreeStage_eq_adjoin_of_fullConstants k K Ω
      (GeometricallyIntegral.functionField_fullConstants f) n,
      ← finiteConstantsInClosure_fieldRange k κ Ω n a]
  have hlabel : ρ σ = (σ.restrictScalars k).restrictNormal κ :=
    fieldSource_arithmetic_restriction_of_finite_base k K κ Ω f p
      (stageGenericBase k Ω f) σ
  change σ ∈ (L).fixingSubgroup ↔ ρ σ ∈ (E).fixingSubgroup
  rw [hstage, hlabel, IntermediateField.mem_fixingSubgroup_iff,
    IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hσ x hx
    apply a.injective
    calc
      a ((σ.restrictScalars k).restrictNormal κ x) = σ (a x) :=
        (σ.restrictScalars k).restrictNormal_commutes κ x
      _ = a x := hσ (a x)
        (IntermediateField.subset_adjoin K _ ⟨⟨x, hx⟩, rfl⟩)
  · intro hσ
    have hconstants : ∀ x ∈ (a.comp (E).val).fieldRange, σ x = x := by
      rintro x ⟨b, rfl⟩
      exact ((σ.restrictScalars k).restrictNormal_commutes κ (b : κ)).symm.trans
        (congrArg (algebraMap κ Ω) (hσ (b : κ) b.property))
    let B := IntermediateField.adjoin K ((a.comp (E).val).fieldRange : Set Ω)
    have hcoeff : σ.toAlgHom.comp B.val = B.val := by
      apply IntermediateField.adjoin_algHom_ext K
      exact hconstants
    intro x hx
    exact DFunLike.congr_fun hcoeff ⟨x, hx⟩

/-- The original ambient label in the actual finite arithmetic quotient. -/
def constantStageArithmeticQuotientHom : Gal(Ω/K) →* (Gal(κ/k) ⧸ (G).toSubgroup) :=
  (QuotientGroup.mk' (G).toSubgroup).comp (ρ).toMonoidHom

local notation "Q" => constantStageArithmeticQuotientHom k κ Ω f n
local notation "r" => (AlgEquiv.restrictNormalHom L : Gal(Ω/K) →* Gal(L/K))

omit [IsNormalIntegral U] [IsLocallyNoetherian U] [GeometricallyConnected f] in
/-- Actual field restriction and the original finite arithmetic label
have precisely the same kernel. -/
theorem constantStageArithmeticQuotientHom_ker :
    let : Algebra k K := f.functionFieldAlgebra
    let : Algebra k Ω :=
      ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K],
    (r).ker = (Q).ker := by
  intro baseAlgebra closureAlgebra closureTower ratFuncAlgebra ratFuncTower functionField
  rw [IntermediateField.restrictNormalHom_ker L]
  apply Subgroup.ext
  intro σ
  change σ ∈ (L).fixingSubgroup ↔ QuotientGroup.mk' (G).toSubgroup (ρ σ) = 1
  exact (constantStage_fixing_iff_arithmetic k κ Ω f n σ).trans
    (QuotientGroup.eq_one_iff (N := (G).toSubgroup) (ρ σ)).symm

omit [IsSepClosed κ] [GeometricallyIntegral f] in
/-- The actual finite arithmetic label is surjective. -/
theorem constantStageArithmeticQuotientHom_surjective : Function.Surjective Q :=
  (QuotientGroup.mk'_surjective (G).toSubgroup).comp
    (constantStageAmbientArithmetic_surjective k κ Ω f)

/-- The restriction quotient of the original ambient Galois group, used
by the exposed finite-stage coordinate equivalence. -/
def stageRestrictionQuotientEquiv :
    let : Algebra k K := f.functionFieldAlgebra
    let : Algebra k Ω :=
      ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K],
    (Gal(Ω/K) ⧸ (r).ker) ≃* Gal(L/K) := by
  intro baseAlgebra closureAlgebra closureTower ratFuncAlgebra ratFuncTower functionField
  exact QuotientGroup.quotientKerEquivOfSurjective r
    (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) («E» := Ω))

/-- The arithmetic quotient coordinate of the original ambient Galois
label, used by the exposed finite-stage coordinate equivalence. -/
def stageArithmeticQuotientEquiv :
    (Gal(Ω/K) ⧸ (Q).ker) ≃* (Gal(κ/k) ⧸ (G).toSubgroup) :=
  QuotientGroup.quotientKerEquivOfSurjective Q
    (constantStageArithmeticQuotientHom_surjective k κ Ω f n)

/-- The finite Galois group of the actual constant-stage field, in the
original common arithmetic quotient coordinates. -/
def constantStageGaloisEquivArithmeticQuotient :
    let : Algebra k K := f.functionFieldAlgebra
    let : Algebra k Ω :=
      ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K],
    Gal(L/K) ≃* (Gal(κ/k) ⧸ (G).toSubgroup) := by
  intro baseAlgebra closureAlgebra closureTower ratFuncAlgebra ratFuncTower functionField
  exact (stageRestrictionQuotientEquiv (k := k) (Ω := Ω) (f := f) (n := n)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq
      (constantStageArithmeticQuotientHom_ker k κ Ω f n)).trans
        (stageArithmeticQuotientEquiv k κ Ω f n))

/-- Restricting an original ambient automorphism gives exactly its
original finite arithmetic label. -/
theorem constantStageGaloisEquivArithmeticQuotient_restrict :
    let : Algebra k K := f.functionFieldAlgebra
    let : Algebra k Ω :=
      ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K],
    ∀ (σ : Gal(Ω/K)),
      constantStageGaloisEquivArithmeticQuotient k κ Ω f n (σ.restrictNormal L) =
        QuotientGroup.mk' (G).toSubgroup (ρ σ) := by
  intro baseAlgebra closureAlgebra closureTower ratFuncAlgebra ratFuncTower functionField σ
  let R := stageRestrictionQuotientEquiv (k := k) (Ω := Ω) (f := f) (n := n)
  let A := stageArithmeticQuotientEquiv k κ Ω f n
  have hR : σ.restrictNormal L = R (QuotientGroup.mk σ) := rfl
  change A (QuotientGroup.quotientMulEquivOfEq
    (constantStageArithmeticQuotientHom_ker k κ Ω f n) (R.symm (σ.restrictNormal L))) = _
  rw [hR, R.symm_apply_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

end SingleCurve

section TwoCurves

variable (k κ Ω₁ Ω₂ : Type) [Field k] [Finite k] [Field κ] [Field Ω₁] [Field Ω₂]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {U₁ U₂ : Scheme}
  [IsIntegral U₁] [IsNormalIntegral U₁] [IsLocallyNoetherian U₁]
  [IsIntegral U₂] [IsNormalIntegral U₂] [IsLocallyNoetherian U₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]
  (f₁ : U₁ ⟶ Spec (.of k)) (f₂ : U₂ ⟶ Spec (.of k))
  [GeometricallyConnected f₁] [GeometricallyIntegral f₁]
  [GeometricallyConnected f₂] [GeometricallyIntegral f₂]

variable (n : ℕ) [NeZero n]

local notation "K₁" => U₁.functionField
local notation "K₂" => U₂.functionField
local notation "L₁" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k K₁ Ω₁ n))
local notation "L₂" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k K₂ Ω₂ n))
local notation "A₁" => constantStageGaloisEquivArithmeticQuotient k κ Ω₁ f₁ n
local notation "A₂" => constantStageGaloisEquivArithmeticQuotient k κ Ω₂ f₂ n
local notation "ρ₁" => constantStageAmbientArithmetic k κ Ω₁ f₁
local notation "ρ₂" => constantStageAmbientArithmetic k κ Ω₂ f₂

/-- The actual Galois groups of equal-degree constant stages are
identified through their same original arithmetic quotient. -/
def constantStageGaloisEquiv :
    let : Algebra k K₁ := f₁.functionFieldAlgebra
    let : Algebra k K₂ := f₂.functionFieldAlgebra
    ∀ [Algebra (RatFunc k) K₁] [IsScalarTower k (RatFunc k) K₁] [FunctionField k K₁]
      [Algebra (RatFunc k) K₂] [IsScalarTower k (RatFunc k) K₂] [FunctionField k K₂],
    Gal(L₁/K₁) ≃* Gal(L₂/K₂) := by
  intro firstBaseAlgebra secondBaseAlgebra firstRatFuncAlgebra firstRatFuncTower firstFunctionField
      secondRatFuncAlgebra secondRatFuncTower secondFunctionField
  exact (A₁).trans (A₂).symm

local notation "θ" => constantStageGaloisEquiv k κ Ω₁ Ω₂ f₁ f₂ n

/-- The stage Galois identification retains the original arithmetic class. -/
theorem constantStageGaloisEquiv_comparison :
    let : Algebra k K₁ := f₁.functionFieldAlgebra
    let : Algebra k K₂ := f₂.functionFieldAlgebra
    ∀ [Algebra (RatFunc k) K₁] [IsScalarTower k (RatFunc k) K₁] [FunctionField k K₁]
      [Algebra (RatFunc k) K₂] [IsScalarTower k (RatFunc k) K₂] [FunctionField k K₂],
    ∀ (τ : Gal(L₁/K₁)), A₂ (θ τ) = A₁ τ := by
  intro firstBaseAlgebra secondBaseAlgebra firstRatFuncAlgebra firstRatFuncTower firstFunctionField
      secondRatFuncAlgebra secondRatFuncTower secondFunctionField τ
  exact (A₂).apply_symm_apply _

/-- Equal original ambient arithmetic labels induce corresponding
actual finite-stage automorphisms. -/
theorem constantStageGaloisEquiv_restrict_of_same_label :
    let : Algebra k K₁ := f₁.functionFieldAlgebra
    let : Algebra k K₂ := f₂.functionFieldAlgebra
    ∀ [Algebra (RatFunc k) K₁] [IsScalarTower k (RatFunc k) K₁] [FunctionField k K₁]
      [Algebra (RatFunc k) K₂] [IsScalarTower k (RatFunc k) K₂] [FunctionField k K₂],
    ∀ (σ₁ : Gal(Ω₁/K₁)) (σ₂ : Gal(Ω₂/K₂)), ρ₂ σ₂ = ρ₁ σ₁ →
      θ (σ₁.restrictNormal L₁) = σ₂.restrictNormal L₂ := by
  intro firstBaseAlgebra secondBaseAlgebra firstRatFuncAlgebra firstRatFuncTower firstFunctionField
      secondRatFuncAlgebra secondRatFuncTower secondFunctionField σ₁ σ₂ hlabel
  apply (A₂).injective
  rw [constantStageGaloisEquiv_comparison,
    constantStageGaloisEquivArithmeticQuotient_restrict,
    constantStageGaloisEquivArithmeticQuotient_restrict, hlabel]

/-- Every actual stage automorphism has ambient lifts on both sides
whose original arithmetic labels agree exactly. Their restrictions are
the original stage automorphism and its specified Galois correspondent. -/
theorem constantStageGaloisEquiv_exists_lifts :
    let : Algebra k K₁ := f₁.functionFieldAlgebra
    let : Algebra k K₂ := f₂.functionFieldAlgebra
    ∀ [Algebra (RatFunc k) K₁] [IsScalarTower k (RatFunc k) K₁] [FunctionField k K₁]
      [Algebra (RatFunc k) K₂] [IsScalarTower k (RatFunc k) K₂] [FunctionField k K₂],
    ∀ (τ : Gal(L₁/K₁)),
      ∃ σ₁ : Gal(Ω₁/K₁), ∃ σ₂ : Gal(Ω₂/K₂),
        σ₁.restrictNormal L₁ = τ ∧ σ₂.restrictNormal L₂ = θ τ ∧ ρ₂ σ₂ = ρ₁ σ₁ := by
  intro firstBaseAlgebra secondBaseAlgebra firstRatFuncAlgebra firstRatFuncTower firstFunctionField
      secondRatFuncAlgebra secondRatFuncTower secondFunctionField τ
  obtain ⟨σ₁, hσ₁⟩ := AlgEquiv.restrictNormalHom_surjective
    (F := K₁) («K₁» := L₁) (E := Ω₁) τ
  obtain ⟨σ₂, hlabel⟩ := constantStageAmbientArithmetic_surjective k κ Ω₂ f₂ (ρ₁ σ₁)
  refine ⟨σ₁, σ₂, hσ₁, ?_, hlabel⟩
  exact (constantStageGaloisEquiv_restrict_of_same_label
    k κ Ω₁ Ω₂ f₁ f₂ n σ₁ σ₂ hlabel).symm.trans (congrArg θ hσ₁)

end TwoCurves

end AnabelianGeometry.FiniteField.ArithmeticSection
