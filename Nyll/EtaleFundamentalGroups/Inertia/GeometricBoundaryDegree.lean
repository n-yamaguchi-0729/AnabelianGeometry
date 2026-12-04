/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.GeometricBoundaryPlaces
public import Nyll.AlgebraicCurves.Places.ConstantExtension.SumDegFiberConstantsEqDeg
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Original boundary degrees from the actual geometric boundary

The actual geometric boundary is identified with places of the original
geometric constant compositum by the existing point-place comparison.
The proved constant-extension degree formula counts the places above
each original boundary place. Hence three distinct actual geometric
boundary points force the sum of the original boundary residue degrees
to exceed one, without a split-boundary assumption.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve FunctionField FunctionField.RayClass
open scoped BigOperators

namespace EtaleFundamentalGroups.Inertia

attribute [local instance]
  AlgebraicGeometry.FiniteEtale.genericPoint_isDominant
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion smoothOpenCurve
  geometricBoundaryConstants geometricBoundaryConstantTower

variable {k : Type u} [Field k] [Finite k]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of k)) [GeometricallyIntegral c]
  [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]
  (Ω : Type u) [Field Ω] [Algebra U.functionField Ω] [Algebra k Ω] [IsSepClosed Ω]
  [Algebra (RatFunc k) U.functionField]

local notation "F" => U.functionField
local notation "C" => separableClosure k Ω
local notation "G" => geometricConstantExtension k F Ω
local notation "Y" => (pullback c (specMap k C) : Scheme)
local notation "pr" => pullback.fst c (specMap k C)
local notation "m" => openSourceBoundaryModulus c j

/-- Three distinct places in the actual geometric boundary imply a strict
degree bound for the original, possibly nonsplit boundary. -/
theorem one_lt_sum_openSourceBoundary_degrees_of_three_geometric_places :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [IsScalarTower k F Ω] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
      (W : Fin 3 → Place C G) (_hW : Function.Injective W),
      (∀ a, m (algebraicConstantPlaceRestrict (K := F) C F (W a)) = 1) →
        (1 : ℤ) < ∑ v ∈ (m).support, (v.deg : ℤ) := by
  intro baseAlgebra ambientTower rationalTower functionField W hW hWboundary
  classical
  have : IsCurveOver k F := FunctionField.isCurveOver k F
  have : Algebra.EssFiniteType k F := FunctionField.essFiniteType k F
  have : IsCurveOver C G := geometricConstantExtension_isCurveOver k F Ω
  have : IsAlgClosed C := geometricConstantField_isAlgClosed k Ω
  have : Algebra.IsIntegral F G :=
    algebraicConstantExtension_isIntegral_over_intermediate (K := F) C F
  let p : Spec (.of F) ⟶ X := U.fromSpecStalk (genericPoint U) ≫ j
  have hp : p ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k F)) :=
    (Category.assoc (U.fromSpecStalk (genericPoint U)) j c).trans
      (fromSpecStalk_genericPoint_comp_base (j ≫ c))
  have hconst (x : F) (hx : IsAlgebraic k x) : x ∈ (algebraMap k F).range :=
    GeometricallyIntegral.genericFieldSource_fullConstants c p hp x hx
  have hgen : Algebra.adjoin F (Set.range (algebraMap C G)) = ⊤ :=
    algebraicConstantExtension_adjoin_constants (K := F) C
  have hcard (v : Place k F) :
      ((Place.fiberConstants C G v).card : ℤ) = (v.deg : ℤ) := by
    have h := Place.sum_deg_fiberConstants_eq_deg_of_isCurveOver hgen hconst v
    simpa only [IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one,
      Finset.sum_const, nsmul_eq_mul, mul_one] using h
  let T : Finset (Place C G) := (m).support.biUnion (Place.fiberConstants C G)
  have hmem (a : Fin 3) : W a ∈ T := by
    refine Finset.mem_biUnion.mpr
      ⟨algebraicConstantPlaceRestrict (K := F) C F (W a), ?_, ?_⟩
    · apply Finsupp.mem_support_iff.mpr
      intro hzero
      exact Nat.one_ne_zero ((hWboundary a).symm.trans hzero)
    · exact Place.mem_fiberConstants.mpr rfl
  have hthree : 3 ≤ T.card := by
    have hsubset : Finset.univ.image W ⊆ T := by
      intro w hw
      obtain ⟨a, _ha, rfl⟩ := Finset.mem_image.mp hw
      exact hmem a
    have h := Finset.card_le_card hsubset
    simpa only [Finset.card_image_of_injective _ hW, Finset.card_univ,
      Fintype.card_fin] using h
  have hupper : (T.card : ℤ) ≤ ∑ v ∈ (m).support, (v.deg : ℤ) := by
    have hnat : T.card ≤ ∑ v ∈ (m).support, (Place.fiberConstants C G v).card :=
      Finset.card_biUnion_le
    have hcast : (T.card : ℤ) ≤
        ((∑ v ∈ (m).support, (Place.fiberConstants C G v).card : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hnat
    rw [Nat.cast_sum] at hcast
    calc
      (T.card : ℤ) ≤ ∑ v ∈ (m).support, ((Place.fiberConstants C G v).card : ℤ) := hcast
      _ = ∑ v ∈ (m).support, (v.deg : ℤ) := Finset.sum_congr rfl (fun v _ => hcard v)
  exact lt_of_lt_of_le (by decide : (1 : ℤ) < 3)
    ((Int.ofNat_le.mpr hthree).trans hupper)

/-- Three distinct points of the actual geometric open complement imply
the needed strict degree bound for the original, possibly nonsplit boundary. -/
theorem one_lt_sum_openSourceBoundary_degrees_of_three_geometric_points
    (z : Fin 3 → closedPoints Y) (hz : Function.Injective z)
    (hboundary : ∀ a, (z a).val ∉ Set.range (pullback.snd j pr)) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [IsScalarTower k F Ω] [IsScalarTower k (RatFunc k) F] [FunctionField k F],
      (1 : ℤ) < ∑ v ∈ (m).support, (v.deg : ℤ) := by
  intro baseAlgebra ambientTower rationalTower functionField
  obtain ⟨e, he⟩ := exists_openSourceGeometricBoundaryPlaceEquiv c j Ω
  let W : Fin 3 → Place C G := fun a => e (z a)
  have hW : Function.Injective W := e.injective.comp hz
  have hWboundary (a : Fin 3) :
      m (algebraicConstantPlaceRestrict (K := F) C F (W a)) = 1 :=
    (he (z a)).mpr (hboundary a)
  exact one_lt_sum_openSourceBoundary_degrees_of_three_geometric_places c j Ω
    W hW hWboundary

/-- The geometric boundary-cardinality condition itself supplies the
three actual points used in the original boundary-degree comparison. -/
theorem one_lt_sum_openSourceBoundary_degrees_of_geometric_card
    (hthree : 3 ≤ Nat.card {z : closedPoints Y |
      z.val ∉ Set.range (pullback.snd j pr)}) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [IsScalarTower k F Ω] [IsScalarTower k (RatFunc k) F] [FunctionField k F],
      (1 : ℤ) < ∑ v ∈ (m).support, (v.deg : ℤ) := by
  intro baseAlgebra ambientTower rationalTower functionField
  let B := {z : closedPoints Y | z.val ∉ Set.range (pullback.snd j pr)}
  have hpositive : 0 < Nat.card B := lt_of_lt_of_le (by decide : 0 < 3) hthree
  have : Finite B := Nat.finite_of_card_ne_zero hpositive.ne'
  let : Fintype B := Fintype.ofFinite B
  have hcard : 3 ≤ Fintype.card B := by
    simpa only [Nat.card_eq_fintype_card] using hthree
  let a : Fin 3 → B := fun i => (Fintype.equivFin B).symm
    ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩
  have ha : Function.Injective a := by
    intro i i' h
    have hfin := (Fintype.equivFin B).symm.injective h
    exact Fin.ext (congrArg (fun t : Fin (Fintype.card B) => t.val) hfin)
  exact one_lt_sum_openSourceBoundary_degrees_of_three_geometric_points c j Ω
    (fun i => (a i).val) (Subtype.val_injective.comp ha) (fun i => (a i).property)

end EtaleFundamentalGroups.Inertia
