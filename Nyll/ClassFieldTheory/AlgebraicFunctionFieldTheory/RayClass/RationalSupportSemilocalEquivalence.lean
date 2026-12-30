/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Finset.Card
public import Nyll.AlgebraicCurves.Places.Degree.FiniteSetOfDegEq
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FiniteSemilocalRaySupport
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayUnitReconstruction

/-! # Semilocal units supported at rational places -/

@[expose] public section

open AlgebraicCurve LocalClassFieldTheory

namespace FunctionField.RayClass

section RationalSupportPlaces

variable (k K : Type*) [Field k] [Finite k] [Field K] [Algebra k K]
  [Algebra.EssFiniteType k K] [IsCurveOver k K]

/-- The finite set of all rational places of the original function field. -/
noncomputable def rationalPlaceSupport : Finset (Place k K) :=
  (Place.finite_setOf_deg_eq k K 1).toFinset

/-- Membership is the original residue degree-one condition. -/
theorem mem_rationalPlaceSupport (v : Place k K) :
    v ∈ rationalPlaceSupport k K ↔ v.deg = 1 :=
  Set.Finite.mem_toFinset (Place.finite_setOf_deg_eq k K 1)

variable {k K}

/-- When the boundary is split, the rational places are exactly its
original boundary places together with its original rational interior places. -/
noncomputable def rationalPlaceSupportDecomposition (m : Modulus k K)
    (hsplit : ∀ v : m.support, v.val.deg = 1) :
    rationalPlaceSupport k K ≃
      m.support ⊕ {v : Place k K // m v = 0 ∧ v.deg = 1} := by
  classical
  exact
    { toFun := fun v => if hv : m v.val = 0 then
        Sum.inr ⟨v.val, hv, (mem_rationalPlaceSupport k K v.val).mp v.property⟩
      else Sum.inl ⟨v.val, Finsupp.mem_support_iff.mpr hv⟩
      invFun := Sum.elim
        (fun v => ⟨v.val, (mem_rationalPlaceSupport k K v.val).mpr (hsplit v)⟩)
        (fun v => ⟨v.val, (mem_rationalPlaceSupport k K v.val).mpr v.property.2⟩)
      left_inv := fun v => by
        by_cases hv : m v.val = 0
        · simp only [dite_eq_left hv, Sum.elim_inr]
        · simp only [dite_eq_right hv, Sum.elim_inl]
      right_inv := fun v => by
        cases v with
        | inl v =>
            dsimp only [Sum.elim_inl]
            exact dite_eq_right (Finsupp.mem_support_iff.mp v.property)
        | inr v =>
            dsimp only [Sum.elim_inr]
            exact dite_eq_left v.property.1 }

variable {k' K' : Type*} [Field k'] [Finite k'] [Field K'] [Algebra k' K']
  [Algebra.EssFiniteType k' K'] [IsCurveOver k' K']
  (m : Modulus k K) (n : Modulus k' K')
  (hsplit : ∀ v : m.support, v.val.deg = 1)
  (hsplit' : ∀ v : n.support, v.val.deg = 1)
  (b : m.support ≃ n.support)
  (i : {v : Place k K // m v = 0 ∧ v.deg = 1} ≃
    {w : Place k' K' // n w = 0 ∧ w.deg = 1})

/-- Glue the supplied boundary and rational interior correspondences on
this finite set only. No correspondence at other closed places is used. -/
noncomputable def rationalSupportPlaceEquiv :
    rationalPlaceSupport k K ≃ rationalPlaceSupport k' K' :=
  (rationalPlaceSupportDecomposition m hsplit).trans
    ((Equiv.sumCongr b i).trans (rationalPlaceSupportDecomposition n hsplit').symm)

/-- The boundary branch keeps exactly the supplied original boundary place. -/
theorem rationalSupportPlaceEquiv_boundary
    (v : rationalPlaceSupport k K) (hv : m v.val ≠ 0) :
    (rationalSupportPlaceEquiv m n hsplit hsplit' b i v).val =
      (b ⟨v.val, Finsupp.mem_support_iff.mpr hv⟩).val := by
  classical
  simp only [rationalSupportPlaceEquiv, Equiv.trans_apply,
    rationalPlaceSupportDecomposition, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    dite_eq_right hv, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]

/-- The interior branch keeps exactly the supplied original rational place. -/
theorem rationalSupportPlaceEquiv_interior
    (v : rationalPlaceSupport k K) (hv : m v.val = 0) :
    (rationalSupportPlaceEquiv m n hsplit hsplit' b i v).val =
      (i ⟨v.val, hv, (mem_rationalPlaceSupport k K v.val).mp v.property⟩).val := by
  classical
  simp only [rationalSupportPlaceEquiv, Equiv.trans_apply,
    rationalPlaceSupportDecomposition, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    dite_eq_left hv, Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]

/-- The actual finite correspondence preserves boundary membership. -/
theorem rationalSupportPlaceEquiv_zero_iff (v : rationalPlaceSupport k K) :
    m v.val = 0 ↔ n (rationalSupportPlaceEquiv m n hsplit hsplit' b i v).val = 0 := by
  by_cases hv : m v.val = 0
  · rw [rationalSupportPlaceEquiv_interior m n hsplit hsplit' b i v hv]
    exact ⟨fun _ => (i ⟨v.val, hv,
      (mem_rationalPlaceSupport k K v.val).mp v.property⟩).property.1, fun _ => hv⟩
  · rw [rationalSupportPlaceEquiv_boundary m n hsplit hsplit' b i v hv]
    exact ⟨fun h => False.elim (hv h), fun h => False.elim
      ((Finsupp.mem_support_iff.mp (b ⟨v.val, Finsupp.mem_support_iff.mpr hv⟩).property) h)⟩

end RationalSupportPlaces

section RationalSupportFunctions

variable {k K k' K' : Type*}
  [Field k] [Finite k] [Field K] [Algebra k K]
  [Algebra.EssFiniteType k K] [IsCurveOver k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
  [FunctionField k K]
  [Field k'] [Finite k'] [Field K'] [Algebra k' K']
  [Algebra.EssFiniteType k' K'] [IsCurveOver k' K']
  [Algebra (RatFunc k') K'] [IsScalarTower k' (RatFunc k') K']
  [FunctionField k' K']

/-- The place map preserves the orders of the matched semilocal functions. -/
def RationalSupportSemilocalOrderComparison (m : Modulus k K) (n : Modulus k' K')
    (e : rationalPlaceSupport k K ≃ rationalPlaceSupport k' K')
    (ε : semilocalUnitsWithDivisorSupport m (rationalPlaceSupport k K) ≃*
      semilocalUnitsWithDivisorSupport n (rationalPlaceSupport k' K')) : Prop :=
  ∀ (u : semilocalUnitsWithDivisorSupport m (rationalPlaceSupport k K))
    (v : rationalPlaceSupport k K),
    (e v).val.ord ((ε u).val : K') = v.val.ord (u.val : K)

/-- The ray map sends the Frobenius of each rational interior place to
the Frobenius of the corresponding place. -/
def RationalSupportFrobeniusComparison (m : Modulus k K) (n : Modulus k' K')
    (e : rationalPlaceSupport k K ≃ rationalPlaceSupport k' K')
    (ρ : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) ≃*
      (localAbsoluteAbelianProfinite K' ⧸ artinRaySubgroup n))
    (hz : ∀ v : rationalPlaceSupport k K, m v.val = 0 ↔ n (e v).val = 0) : Prop :=
  ∀ (v : rationalPlaceSupport k K) (hv : m v.val = 0),
    ρ (arithmeticRayFrobenius m v.val hv) =
      arithmeticRayFrobenius n (e v).val ((hz v).mp hv)

/-- The place map sends the restriction of each cusp to the restriction
of its matched cusp. -/
def RationalSupportCuspComparison {B C : Type*} (τ : B ≃ C)
    (r : B → Place k K) (r' : C → Place k' K')
    (e : rationalPlaceSupport k K ≃ rationalPlaceSupport k' K') : Prop :=
  ∀ s (hs : r s ∈ rationalPlaceSupport k K), (e ⟨r s, hs⟩).val = r' (τ s)

/-- The prescribed ray map carries the local Artin symbol at each original
boundary place to the symbol of the corresponding semilocal function. -/
def RationalSupportSemilocalArtinComparison (m : Modulus k K) (n : Modulus k' K')
    (e : rationalPlaceSupport k K ≃ rationalPlaceSupport k' K')
    (ε : semilocalUnitsWithDivisorSupport m (rationalPlaceSupport k K) ≃*
      semilocalUnitsWithDivisorSupport n (rationalPlaceSupport k' K'))
    (ρ : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) ≃*
      (localAbsoluteAbelianProfinite K' ⧸ artinRaySubgroup n)) : Prop :=
  ∀ (u : semilocalUnitsWithDivisorSupport m (rationalPlaceSupport k K))
    (v : rationalPlaceSupport k K) (_ : m v.val ≠ 0),
    localRayAbsoluteArtin n (e v).val
        (principalToRayRestrictedProduct n (ε u).val (e v).val) =
      ρ (localRayAbsoluteArtin m v.val (principalToRayRestrictedProduct m u.val v.val))

/-- The comparison of rational places in the cusp and ray coordinates of a stage. -/
structure RationalSupportPlaceMatch (m : Modulus k K) (n : Modulus k' K')
    (ρ : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) ≃*
      (localAbsoluteAbelianProfinite K' ⧸ artinRaySubgroup n))
    {B C : Type*} (τ : B ≃ C) (r : B → Place k K) (r' : C → Place k' K') where
  /-- The actual equivalence of rational places. -/
  equiv : rationalPlaceSupport k K ≃ rationalPlaceSupport k' K'
  /-- The equivalence carries interior places to interior places. -/
  zero_iff : ∀ v : rationalPlaceSupport k K, m v.val = 0 ↔ n (equiv v).val = 0
  /-- The equivalence agrees with the original cusp matching. -/
  cusp : RationalSupportCuspComparison τ r r' equiv
  /-- The equivalence agrees with the ray map on Frobenius. -/
  frobenius : RationalSupportFrobeniusComparison m n equiv ρ zero_iff

/-- The semilocal comparison with its order and Artin compatibilities. -/
structure RationalSupportSemilocalMatch (m : Modulus k K) (n : Modulus k' K')
    (e : rationalPlaceSupport k K ≃ rationalPlaceSupport k' K')
    (ρ : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) ≃*
      (localAbsoluteAbelianProfinite K' ⧸ artinRaySubgroup n)) where
  /-- The actual equivalence of supported semilocal units. -/
  equiv : semilocalUnitsWithDivisorSupport m (rationalPlaceSupport k K) ≃*
    semilocalUnitsWithDivisorSupport n (rationalPlaceSupport k' K')
  /-- The matched units have the same orders at corresponding places. -/
  order : RationalSupportSemilocalOrderComparison m n e equiv
  /-- The matched units have corresponding boundary Artin symbols. -/
  artin : RationalSupportSemilocalArtinComparison m n e equiv ρ

/-- The semilocal equivalence realizes the prescribed rational-place and ray maps
on orders, Artin symbols, and residue value one. -/
def RationalSupportSemilocalComparison (m : Modulus k K) (n : Modulus k' K')
    (e : rationalPlaceSupport k K ≃ rationalPlaceSupport k' K')
    (ρ : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) ≃*
      (localAbsoluteAbelianProfinite K' ⧸ artinRaySubgroup n)) : Prop :=
  let S := rationalPlaceSupport k K
  let T := rationalPlaceSupport k' K'
  ∃ ε : semilocalUnitsWithDivisorSupport m S ≃* semilocalUnitsWithDivisorSupport n T,
    RationalSupportSemilocalOrderComparison m n e ε ∧
    RationalSupportSemilocalArtinComparison m n e ε ρ ∧
    (∀ (u : semilocalUnitsWithDivisorSupport m S) (v : S)
      (_ : m v.val = 1) (_ : n (e v).val = 1),
      v.val.HasValue (u.val : K) 1 ↔ (e v).val.HasValue ((ε u).val : K') 1)

/-- The original ray comparison, its rational Frobenius values, and its
ordinary boundary-unit images construct an actual equivalence of functions
with rational divisor support. Its orders, boundary symbols, and residue
value-one conditions are retained. The local unit equivalences are produced
by actual injective Artin maps inside the proof. -/
theorem exists_rationalSupportSemilocalEquiv_of_ray
    (m : Modulus k K) (n : Modulus k' K')
    (hsplit : ∀ v : m.support, v.val.deg = 1)
    (hsplit' : ∀ v : n.support, v.val.deg = 1)
    (b : m.support ≃ n.support)
    (i : {v : Place k K // m v = 0 ∧ v.deg = 1} ≃
      {w : Place k' K' // n w = 0 ∧ w.deg = 1})
    (ρ : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) ≃*
      (localAbsoluteAbelianProfinite K' ⧸ artinRaySubgroup n))
    (hcard : 1 < m.support.card)
    (hfrob : ∀ v, ρ (arithmeticRayFrobenius m v.val v.property.1) =
      arithmeticRayFrobenius n (i v).val (i v).property.1)
    (himage : ∀ v : m.support,
      ((localRayFactorUnits m v.val).map (localRayAbsoluteArtin m v.val)).map
        ρ.toMonoidHom =
      (localRayFactorUnits n (b v).val).map (localRayAbsoluteArtin n (b v).val)) :
    let e := rationalSupportPlaceEquiv m n hsplit hsplit' b i
    RationalSupportSemilocalComparison m n e ρ := by
  intro e
  unfold RationalSupportSemilocalComparison
  intro S T
  have hcard' : 1 < n.support.card := by
    have hb := Nat.card_congr b
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at hb
    exact hb ▸ hcard
  have hm : m ≠ 0 := by
    intro h
    have hc : 1 < 0 := by simpa only [h, Finsupp.support_zero, Finset.card_empty] using hcard
    omega
  have hn : n ≠ 0 := by
    intro h
    have hc : 1 < 0 := by simpa only [h, Finsupp.support_zero, Finset.card_empty] using hcard'
    omega
  have hS : m.support ⊆ S := fun v hv =>
    (mem_rationalPlaceSupport k K v).mpr (hsplit ⟨v, hv⟩)
  have hT : n.support ⊆ T := fun v hv =>
    (mem_rationalPlaceSupport k' K' v).mpr (hsplit' ⟨v, hv⟩)
  have hzero : ∀ v : S, m v.val = 0 ↔ n (e v).val = 0 :=
    rationalSupportPlaceEquiv_zero_iff m n hsplit hsplit' b i
  have hlocal (v : S) (hv : m v.val ≠ 0) :
      ∃! φ : localRayFactorUnits m v.val ≃* localRayFactorUnits n (e v).val,
        ∀ a, localRayAbsoluteArtin n (e v).val (φ a).val =
          ρ (localRayAbsoluteArtin m v.val a.val) := by
    apply existsUnique_localRayUnitEquiv_of_image m v.val n (e v).val ρ
    · rw [rationalSupportPlaceEquiv_boundary m n hsplit hsplit' b i v hv]
      exact himage ⟨v.val, Finsupp.mem_support_iff.mpr hv⟩
    · obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne hcard v.val
      exact ⟨w, hne, Finsupp.mem_support_iff.mp hw⟩
    · obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne hcard' (e v).val
      exact ⟨w, hne, Finsupp.mem_support_iff.mp hw⟩
  let φ (v : S) (hv : m v.val ≠ 0) := (hlocal v hv).exists.choose
  have hφ (v : S) (hv : m v.val ≠ 0) (a : localRayFactorUnits m v.val) :
      localRayAbsoluteArtin n (e v).val (φ v hv a).val =
        ρ (localRayAbsoluteArtin m v.val a.val) := (hlocal v hv).exists.choose_spec a
  have hf (v : S) (hv : m v.val = 0) :
      ρ (arithmeticRayFrobenius m v.val hv) =
        arithmeticRayFrobenius n (e v).val ((hzero v).mp hv) := by
    have h := hfrob ⟨v.val, hv, (mem_rationalPlaceSupport k K v.val).mp v.property⟩
    dsimp only [e]
    simpa only [rationalSupportPlaceEquiv_interior m n hsplit hsplit' b i v hv] using h
  let ε := semilocalUnitsWithDivisorSupportEquivOfRay
    m n S T e hzero φ ρ hf hφ hS hT hm hn
  refine ⟨ε, semilocalUnitsWithDivisorSupportEquivOfRay_order
    m n S T e hzero φ ρ hf hφ hS hT hm hn, ?_,
    semilocalUnitsWithDivisorSupportEquivOfRay_boundary_hasValue
      m n S T e hzero φ ρ hf hφ hS hT hm hn⟩
  intro u v hv
  let a := principalToSemilocalRayFinite m S u v
  have hc : principalToRayRestrictedProduct n (ε u).val (e v).val =
      (semilocalRayFactorEquiv m n v.val (e v).val (hzero v) (φ v) a).val :=
    (congrArg (fun z : ∀ w : T, semilocalRayFactor n w.val => (z (e v)).val)
      (semilocalUnitsWithDivisorSupportEquivOfRay_principal
        m n S T e hzero φ ρ hf hφ hS hT hm hn u)).trans
      (congrArg Subtype.val (semilocalRayFiniteEquiv_apply m n S T e hzero φ
        (principalToSemilocalRayFinite m S u) v))
  rw [hc, semilocalRayFactorEquiv_boundary m n v.val (e v).val (hzero v) (φ v) hv a]
  exact hφ v hv ⟨a.val, a.property (Finsupp.mem_support_iff.mpr hv)⟩

end RationalSupportFunctions

end FunctionField.RayClass
