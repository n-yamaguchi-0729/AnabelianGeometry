/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.ConstantExtension.RamificationIndexForgetConstantsEqOneAdjoinRangeEqTop
public import Nyll.AlgebraicCurves.Places.Residue.ConstantResidueRationality
public import Nyll.AlgebraicCurves.Places.ValuationRings.EqComapToValuationSubringEq
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FiniteConstantRayReindex
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RationalSupportSemilocalEquivalence
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayBaseChange

/-! # Constant base change of ray comparisons on rationally supported units -/

@[expose] public section

open AlgebraicCurve LocalClassFieldTheory

namespace FunctionField.RayClass

section RationalSupportBaseChange

variable {E F K L : Type*} [Field E] [Finite E] [Field F] [Finite F]
  [Field K] [Field L] [Algebra E F] [Algebra E K] [Algebra E L] [Algebra F L]
  [Algebra K L] [IsScalarTower E F L] [IsScalarTower E K L]
  [FiniteDimensional E F] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [Algebra.EssFiniteType E K] [IsCurveOver E K]
  [Algebra.EssFiniteType F L] [IsCurveOver F L]
  (hgen : Algebra.adjoin K (Set.range (algebraMap F L)) = ⊤)
  (m : Modulus E K) (n : Modulus F L)
  (hmod : modulusForgetConstants E F L n = reindexAlongPlaces L m)

/-- Actual inclusion in a constant compositum preserves rational divisor
support. A place above a rational place is rational over the larger constants;
all other orders of the same original function vanish. -/
noncomputable def rationalSupportUnitsBaseChange :
    semilocalUnitsWithDivisorSupport m (rationalPlaceSupport E K) →*
      semilocalUnitsWithDivisorSupport n (rationalPlaceSupport F L) :=
  ((Units.map (algebraMap K L)).comp
    (semilocalUnitsWithDivisorSupport m (rationalPlaceSupport E K)).subtype).codRestrict
    (semilocalUnitsWithDivisorSupport n (rationalPlaceSupport F L)) (by
      intro u
      constructor
      · intro w hw
        let v := (w.forgetConstants (K := E)).restrict K
        have hmv : m v = n w :=
          (congrArg (fun q : Modulus E L => q (w.forgetConstants (K := E))) hmod).symm.trans
            (modulusForgetConstants_forgetConstants E F L n w)
        have hv : v ∈ m.support :=
          Finsupp.mem_support_iff.mpr fun hz =>
            (Finsupp.mem_support_iff.mp hw) (hmv.symm.trans hz)
        change (w.forgetConstants (K := E)).ord (algebraMap K L (u.val : K)) = 0
        rw [Place.ord_restrict, u.property.1 v hv, mul_zero]
      · intro w hw
        let v := (w.forgetConstants (K := E)).restrict K
        have hv : v ∉ rationalPlaceSupport E K := by
          intro hv
          have hr : w.IsRational := Place.isRational_of_constantExtension_degree_dvd hgen w (by
            rw [(mem_rationalPlaceSupport E K v).mp hv]
            exact one_dvd _)
          exact hw ((mem_rationalPlaceSupport F L w).mpr
            ((w.isRational_iff_deg_eq_one).mp hr))
        change (w.forgetConstants (K := E)).ord (algebraMap K L (u.val : K)) = 0
        rw [Place.ord_restrict, u.property.2 v hv, mul_zero])

/-- The supported-unit transition is the original field embedding. -/
theorem rationalSupportUnitsBaseChange_coe
    (u : semilocalUnitsWithDivisorSupport m (rationalPlaceSupport E K)) :
    (rationalSupportUnitsBaseChange hgen m n hmod u).val =
      Units.map (algebraMap K L) u.val := rfl

/-- Every original order is unchanged in a finite constant extension. -/
theorem rationalSupportUnitsBaseChange_order
    (u : semilocalUnitsWithDivisorSupport m (rationalPlaceSupport E K)) (w : Place F L) :
    w.ord ((rationalSupportUnitsBaseChange hgen m n hmod u).val : L) =
      ((w.forgetConstants (K := E)).restrict K).ord (u.val : K) := by
  change (w.forgetConstants (K := E)).ord (algebraMap K L (u.val : K)) = _
  rw [Place.ord_restrict,
    Place.ramificationIndex_forgetConstants_eq_one_of_adjoin_range_eq_top hgen w,
    Nat.cast_one, one_mul]

end RationalSupportBaseChange

end FunctionField.RayClass

namespace FunctionField.RayClass

section RationalSupportOverlap

/-- At a place above a rational place, transfer takes the local Artin symbol
of the function to the symbol of its image under the given field map. -/
def RationalSupportPrincipalArtinTransition
    {E F K L : Type*} [Field E] [Finite E] [Field F] [Finite F] [Field K] [Field L]
    [Algebra E K] [Algebra F L]
    [Algebra (RatFunc E) K] [IsScalarTower E (RatFunc E) K] [FunctionField E K]
    [HasPrincipalDivisors E K]
    [Algebra (RatFunc F) L] [IsScalarTower F (RatFunc F) L] [FunctionField F L]
    [HasPrincipalDivisors F L]
    (m : Modulus E K) (n : Modulus F L) (restrict : Place F L → Place E K)
    (t : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) →*
      (localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup n)) (f : K →+* L) : Prop :=
  ∀ (w : Place F L) (_ : (restrict w).IsRational) (a : Kˣ),
    t (localRayAbsoluteArtin m (restrict w) (principalToRayRestrictedProduct m a (restrict w))) =
      localRayAbsoluteArtin n w (principalToRayRestrictedProduct n (Units.map f.toMonoidHom a) w)

variable {E F K₁ K₂ L₁ L₂ : Type*}
  [Field E] [Finite E] [Field F] [Finite F] [Algebra E F] [FiniteDimensional E F]
  [Field K₁] [Algebra E K₁] [Algebra (RatFunc E) K₁] [IsScalarTower E (RatFunc E) K₁]
  [FunctionField E K₁]
  [Algebra.EssFiniteType E K₁] [IsCurveOver E K₁]
  [Field K₂] [Algebra E K₂] [Algebra (RatFunc E) K₂] [IsScalarTower E (RatFunc E) K₂]
  [FunctionField E K₂]
  [Algebra.EssFiniteType E K₂] [IsCurveOver E K₂]
  [Field L₁] [Algebra E L₁] [Algebra F L₁] [Algebra K₁ L₁]
  [IsScalarTower E F L₁] [IsScalarTower E K₁ L₁]
  [FiniteDimensional K₁ L₁] [Algebra.IsSeparable K₁ L₁]
  [Algebra (RatFunc F) L₁] [IsScalarTower F (RatFunc F) L₁]
  [FunctionField F L₁]
  [Algebra.EssFiniteType F L₁] [IsCurveOver F L₁]
  [Field L₂] [Algebra E L₂] [Algebra F L₂] [Algebra K₂ L₂]
  [IsScalarTower E F L₂] [IsScalarTower E K₂ L₂]
  [FiniteDimensional K₂ L₂] [Algebra.IsSeparable K₂ L₂]
  [Algebra (RatFunc F) L₂] [IsScalarTower F (RatFunc F) L₂]
  [FunctionField F L₂]
  [Algebra.EssFiniteType F L₂] [IsCurveOver F L₂]
  (hgen₁ : Algebra.adjoin K₁ (Set.range (algebraMap F L₁)) = ⊤)
  (hgen₂ : Algebra.adjoin K₂ (Set.range (algebraMap F L₂)) = ⊤)
  (m₁ : Modulus E K₁) (m₂ : Modulus E K₂)
  (n₁ : Modulus F L₁) (n₂ : Modulus F L₂)
  (hmod₁ : modulusForgetConstants E F L₁ n₁ = reindexAlongPlaces L₁ m₁)
  (hmod₂ : modulusForgetConstants E F L₂ n₂ = reindexAlongPlaces L₂ m₂)

local notation "S₁" => rationalPlaceSupport E K₁
local notation "S₂" => rationalPlaceSupport E K₂
local notation "T₁" => rationalPlaceSupport F L₁
local notation "T₂" => rationalPlaceSupport F L₂
local notation "U₁" => semilocalUnitsWithDivisorSupport m₁ S₁
local notation "U₂" => semilocalUnitsWithDivisorSupport m₂ S₂
local notation "V₁" => semilocalUnitsWithDivisorSupport n₁ T₁
local notation "V₂" => semilocalUnitsWithDivisorSupport n₂ T₂
local notation "b₁" => rationalSupportUnitsBaseChange hgen₁ m₁ n₁ hmod₁
local notation "b₂" => rationalSupportUnitsBaseChange hgen₂ m₂ n₂ hmod₂
local notation "res₁" => fun w : Place F L₁ => Place.restrict K₁ (Place.forgetConstants (K := E) w)
local notation "res₂" => fun w : Place F L₂ => Place.restrict K₂ (Place.forgetConstants (K := E) w)
local notation "R₁" => localAbsoluteAbelianProfinite K₁ ⧸ artinRaySubgroup m₁
local notation "R₂" => localAbsoluteAbelianProfinite K₂ ⧸ artinRaySubgroup m₂
local notation "Q₁" => localAbsoluteAbelianProfinite L₁ ⧸ artinRaySubgroup n₁
local notation "Q₂" => localAbsoluteAbelianProfinite L₂ ⧸ artinRaySubgroup n₂

omit [FiniteDimensional E F]
  [Algebra (RatFunc E) K₁] [IsScalarTower E (RatFunc E) K₁] [FunctionField E K₁]
  [Algebra (RatFunc E) K₂] [IsScalarTower E (RatFunc E) K₂] [FunctionField E K₂]
  [FiniteDimensional K₁ L₁]
  [Algebra (RatFunc F) L₁] [IsScalarTower F (RatFunc F) L₁] [FunctionField F L₁]
  [FiniteDimensional K₂ L₂]
  [Algebra (RatFunc F) L₂] [IsScalarTower F (RatFunc F) L₂] [FunctionField F L₂] in
/-- A one-sided rational-place restriction square reflects restriction
as well. Rational source lifts exist, and a rational target place has a
unique extension in the actual constant compositum. -/
theorem rationalSupportPlaceEquiv_restrict_iff
    (hgen : IntermediateField.adjoin F (Set.range (algebraMap K₂ L₂)) = ⊤)
    (e : S₁ ≃ S₂) (f : T₁ ≃ T₂)
    (hplaces : ∀ (v : S₁) (w : T₁),
      res₁ w.val = v.val → res₂ (f w).val = (e v).val)
    (hlift : ∀ v : S₁, ∃ w : T₁, res₁ w.val = v.val)
    (v : S₁) (w : T₁) : res₁ w.val = v.val ↔ res₂ (f w).val = (e v).val := by
  refine ⟨hplaces v w, ?_⟩
  intro h
  obtain ⟨z, hz⟩ := hlift v
  have hrat : (e v).val.IsRational := ((e v).val.isRational_iff_deg_eq_one).mpr
    ((mem_rationalPlaceSupport E K₂ (e v).val).mp (e v).property)
  have heq : (f w).val = (f z).val :=
    Place.eq_of_comap_toValuationSubring_eq_of_isRational hgen (e v).val hrat
      (f w).val (f z).val (congrArg Place.toValuationSubring h)
        (congrArg Place.toValuationSubring (hplaces v z hz))
  exact (congrArg (fun q : T₁ => res₁ q.val) (f.injective (Subtype.ext heq))).trans hz

/-- Rational place compatibility and the actual local Artin transfer squares
force equality of the recovered semilocal functions on overlapping constant
stages. Equality is in the original function field, including its constants.
Only rational divisor support is used; no map on the other places is needed. -/
theorem rationalSupportSemilocalEquiv_baseChange
    (e : S₁ ≃ S₂) (f : T₁ ≃ T₂) (ε : U₁ ≃* U₂) (η : V₁ ≃* V₂)
    (hzero : ∀ v : S₁, m₁ v.val = 0 ↔ m₂ (e v).val = 0)
    (hzero' : ∀ w : T₁, n₁ w.val = 0 ↔ n₂ (f w).val = 0)
    (hplaces : ∀ (v : S₁) (w : T₁),
      res₁ w.val = v.val ↔ res₂ (f w).val = (e v).val)
    (hsplit : ∀ v : m₂.support, v.val.deg = 1)
    (hcard : 1 < n₂.support.card)
    (horder : RationalSupportSemilocalOrderComparison m₁ m₂ e ε)
    (horder' : RationalSupportSemilocalOrderComparison n₁ n₂ f η)
    (ρ : R₁ ≃* R₂) (σ : Q₁ ≃* Q₂) (t₁ : R₁ →* Q₁) (t₂ : R₂ →* Q₂)
    (htransfer : ∀ a, σ (t₁ a) = t₂ (ρ a))
    (hboundary : RationalSupportSemilocalArtinComparison m₁ m₂ e ε ρ)
    (hboundary' : RationalSupportSemilocalArtinComparison n₁ n₂ f η σ)
    (hlocal₁ : RationalSupportPrincipalArtinTransition m₁ n₁ res₁ t₁ (algebraMap K₁ L₁))
    (hlocal₂ : RationalSupportPrincipalArtinTransition m₂ n₂ res₂ t₂ (algebraMap K₂ L₂))
    (u : U₁) : η (b₁ u) = b₂ (ε u) := by
  classical
  unfold RationalSupportSemilocalArtinComparison at hboundary hboundary'
  unfold RationalSupportPrincipalArtinTransition at hlocal₁ hlocal₂
  let a : semilocalUnits (n₂.support : Set (Place F L₂)) :=
    ⟨(η (b₁ u)).val, (η (b₁ u)).property.1⟩
  let b : semilocalUnits (n₂.support : Set (Place F L₂)) :=
    ⟨(b₂ (ε u)).val, (b₂ (ε u)).property.1⟩
  have horders (W : Place F L₂) : W.ord (a.val : L₂) = W.ord (b.val : L₂) := by
    by_cases hW : W ∈ T₂
    · let w := f.symm ⟨W, hW⟩
      have hw : (f w).val = W := congrArg Subtype.val (f.apply_symm_apply ⟨W, hW⟩)
      rw [← hw]
      have hc : (res₁ w.val).ord (u.val : K₁) = (res₂ (f w).val).ord ((ε u).val : K₂) := by
        by_cases hv : res₁ w.val ∈ S₁
        · let v : S₁ := ⟨res₁ w.val, hv⟩
          rw [(hplaces v w).mp rfl]
          exact (horder u v).symm
        · have hv' : res₂ (f w).val ∉ S₂ := by
            intro h
            let v := e.symm ⟨res₂ (f w).val, h⟩
            have he : res₂ (f w).val = (e v).val :=
              (congrArg Subtype.val (e.apply_symm_apply ⟨res₂ (f w).val, h⟩)).symm
            exact hv (((hplaces v w).mpr he).symm ▸ v.property)
          exact (u.property.2 (res₁ w.val) hv).trans
            ((ε u).property.2 (res₂ (f w).val) hv').symm
      exact (horder' (b₁ u) w).trans
        ((rationalSupportUnitsBaseChange_order hgen₁ m₁ n₁ hmod₁ u w.val).trans
          (hc.trans
            (rationalSupportUnitsBaseChange_order hgen₂ m₂ n₂ hmod₂ (ε u) (f w).val).symm))
    · exact ((η (b₁ u)).property.2 W hW).trans ((b₂ (ε u)).property.2 W hW).symm
  have hsymbols (W : n₂.support) :
      localRayAbsoluteArtin n₂ W.val (principalToRayRestrictedProduct n₂ a.val W.val) =
        localRayAbsoluteArtin n₂ W.val (principalToRayRestrictedProduct n₂ b.val W.val) := by
    have hmodW : m₂ (res₂ W.val) = n₂ W.val :=
      (congrArg (fun q : Modulus E L₂ => q (W.val.forgetConstants (K := E))) hmod₂).symm.trans
        (modulusForgetConstants_forgetConstants E F L₂ n₂ W.val)
    have hW : n₂ W.val ≠ 0 := Finsupp.mem_support_iff.mp W.property
    have hlower : m₂ (res₂ W.val) ≠ 0 := fun h => hW (hmodW.symm.trans h)
    have hdegree := hsplit ⟨res₂ W.val, Finsupp.mem_support_iff.mpr hlower⟩
    have hrat : (res₂ W.val).IsRational := ((res₂ W.val).isRational_iff_deg_eq_one).mpr hdegree
    have hWrat : W.val.IsRational := Place.isRational_of_constantExtension_degree_dvd
      hgen₂ W.val (by rw [hdegree]; exact one_dvd _)
    let v := e.symm ⟨res₂ W.val, (mem_rationalPlaceSupport E K₂ (res₂ W.val)).mpr hdegree⟩
    let w := f.symm ⟨W.val, (mem_rationalPlaceSupport F L₂ W.val).mpr
      ((W.val.isRational_iff_deg_eq_one).mp hWrat)⟩
    have he : (e v).val = res₂ W.val := congrArg Subtype.val (e.apply_symm_apply _)
    have hf : (f w).val = W.val := congrArg Subtype.val (f.apply_symm_apply _)
    have hr : res₁ w.val = v.val :=
      (hplaces v w).mpr ((congrArg res₂ hf).trans he.symm)
    have hv : m₁ v.val ≠ 0 := by
      intro h
      exact hlower ((congrArg m₂ he).symm.trans ((hzero v).mp h))
    have hw : n₁ w.val ≠ 0 := by
      intro h
      exact hW ((congrArg n₂ hf).symm.trans ((hzero' w).mp h))
    have hrat₁ : (res₁ w.val).IsRational := by
      rw [hr]
      exact (v.val.isRational_iff_deg_eq_one).mpr
        ((mem_rationalPlaceSupport E K₁ v.val).mp v.property)
    have hl₁ := (congrArg (fun P : Place E K₁ => t₁
      (localRayAbsoluteArtin m₁ P (principalToRayRestrictedProduct m₁ u.val P))) hr.symm).trans
        (hlocal₁ w.val hrat₁ u.val)
    have hl₂ := (congrArg (fun P : Place E K₂ => t₂
      (localRayAbsoluteArtin m₂ P (principalToRayRestrictedProduct m₂ (ε u).val P))) he).trans
        (hlocal₂ W.val hrat (ε u).val)
    calc
      _ = localRayAbsoluteArtin n₂ (f w).val
          (principalToRayRestrictedProduct n₂ (η (b₁ u)).val (f w).val) :=
        congrArg (fun P : Place F L₂ => localRayAbsoluteArtin n₂ P
          (principalToRayRestrictedProduct n₂ a.val P)) hf.symm
      _ = σ (localRayAbsoluteArtin n₁ w.val
          (principalToRayRestrictedProduct n₁ (b₁ u).val w.val)) := hboundary' (b₁ u) w hw
      _ = σ (t₁ (localRayAbsoluteArtin m₁ v.val
          (principalToRayRestrictedProduct m₁ u.val v.val))) := congrArg σ hl₁.symm
      _ = t₂ (ρ (localRayAbsoluteArtin m₁ v.val
          (principalToRayRestrictedProduct m₁ u.val v.val))) := htransfer _
      _ = t₂ (localRayAbsoluteArtin m₂ (e v).val
          (principalToRayRestrictedProduct m₂ (ε u).val (e v).val)) :=
        congrArg t₂ (hboundary u v hv).symm
      _ = localRayAbsoluteArtin n₂ W.val
          (principalToRayRestrictedProduct n₂ b.val W.val) := hl₂
  exact Subtype.ext (congrArg
    (fun x : semilocalUnits (n₂.support : Set (Place F L₂)) => x.val)
    (semilocalUnit_eq_of_orders_of_boundaryArtin n₂ hcard a b horders hsymbols))

end RationalSupportOverlap

end FunctionField.RayClass
