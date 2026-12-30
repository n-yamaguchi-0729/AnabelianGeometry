/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ValueRecovery
public import Nyll.NeukirchUchida.Positive.KummerValues
public import Nyll.NeukirchUchida.Positive.Rank.FullEquivalence
public import Nyll.NeukirchUchida.Positive.Rank.IntegralValues

/-! # Recovering the unit predicate from Kummer transport at all exponents -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField KummerMap Horizontal

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {d : ℕ} {U : ValuationSubring A}

local notation "P" => perfectClosure K A

/-- At every finite level over the perfection, the prime-to-characteristic
unit classes recover the unit predicate for the actual restricted valuation. -/
theorem unit_iff_coprime_fixedField (p : ℕ) [Fact p.Prime] [CharP K p]
    (b : ValueBasis (U.comap (algebraMap K A)) d) (H : OpenSubgroup Gal(A/P))
    (x : (fixedField H.toSubgroup)ˣ) :
    x ∈ (U.comap (algebraMap (fixedField H.toSubgroup) A)).unitGroup ↔
      ∀ n : ℕ, p.Coprime n →
        classOf n x ∈ unitClasses (U.comap (algebraMap (fixedField H.toSubgroup) A)) n := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  let F := fixedField H.toSubgroup
  have : FiniteDimensional P F := finiteDimensional_fixedField_of_isOpen _ H.isOpen
  let _ : Algebra K F := ((algebraMap P F).comp (algebraMap K P)).toAlgebra
  have : IsScalarTower K P F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact unit_iff_coprime_unitClasses (K := K) (p := p) (U.comap (algebraMap F A)) P b x

variable {L B : Type*} [Field L] [Field B] [Algebra L B] [IsAlgClosure L B]
    [Infinite K] [Infinite L] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {W : ValuationSubring B}

local notation "ψ" => onPerfections φ

include k l in
/-- A pair of representatives matching at every exponent has matching unit
predicates, even if the coefficient choices vary with the exponent. -/
theorem unit_iff_of_all_rel {e : ℕ} (b : ValueBasis (U.comap (algebraMap K A)) d)
    (b' : ValueBasis (W.comap (algebraMap L B)) e)
    (hi : ∀ g, g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L)
    (H : OpenSubgroup Gal(A/P)) {x : (imageFixedField ψ H)ˣ} {y : (fixedField H.toSubgroup)ˣ}
    (h : ∀ n : ℕ, [NeZero n] → ∃ χ : rootsOfUnity n B ≃* rootsOfUnity n A,
      Rel ψ H χ (x : imageFixedField ψ H) (y : fixedField H.toSubgroup)) :
    x ∈ (W.comap (algebraMap (imageFixedField ψ H) B)).unitGroup ↔
      y ∈ (U.comap (algebraMap (fixedField H.toSubgroup) A)).unitGroup := by
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  refine (unit_iff_coprime_fixedField p b' (target ψ H) x).trans
    (Iff.trans ?_ (unit_iff_coprime_fixedField p b H y).symm)
  refine forall_congr' fun n ↦ forall_congr' fun hn ↦ ?_
  have : NeZero n := ⟨by
    rintro rfl
    exact hp.out.ne_one (by simpa only [Nat.coprime_zero_right] using hn)⟩
  obtain ⟨χ, hχ⟩ := h n
  exact unitClasses_onPerfections k l hi H n hχ

/-- At full rational rank the unit test only uses the group isomorphism
and the Kummer relation, with no valuation basis given as input. -/
theorem fullRank_unit_iff_of_all_rel (hd : Algebra.trdeg k K = d)
    (u : {U : ValuationSubring A // ValueRankAtLeast K d U})
    (H : OpenSubgroup Gal(A/P)) {x : (imageFixedField ψ H)ˣ} {y : (fixedField H.toSubgroup)ˣ}
    (h : ∀ n : ℕ, [NeZero n] → ∃ χ : rootsOfUnity n B ≃* rootsOfUnity n A,
      Rel ψ H χ (x : imageFixedField ψ H) (y : fixedField H.toSubgroup)) :
    x ∈ ((fullRankEquiv k l φ hd u).val.comap (algebraMap (imageFixedField ψ H) B)).unitGroup ↔
      y ∈ (u.val.comap (algebraMap (fixedField H.toSubgroup) A)).unitGroup := by
  obtain ⟨a, ha⟩ := u.property
  obtain ⟨b, hb⟩ := (fullRankEquiv k l φ hd u).property
  obtain ⟨v⟩ := full_value_basis k ha hd.le
  obtain ⟨w⟩ := full_value_basis l hb (trdeg_nat_of_iso k l φ hd).le
  exact unit_iff_of_all_rel k l v w (fullRankEquiv_inertia k l φ hd u) H h

end Nyll.NeukirchUchida.Positive
