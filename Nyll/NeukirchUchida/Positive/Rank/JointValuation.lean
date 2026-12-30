/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.JointRigidity
public import Nyll.NeukirchUchida.Positive.Rank.PrimaryLog
public import Nyll.NeukirchUchida.Positive.SeparableGalois

/-! # A common valuation for an entire closed family of Kummer characters -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic Rigid

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

private theorem add_exponents [IsAlgClosed A] {ζ : A} {s t : Gal(A/K)}
    {a b c : K → ZMod ℓ}
    (ha : Cyclotomic.Exponents (algebraMap K A) ζ s a)
    (hb : Cyclotomic.Exponents (algebraMap K A) ζ t b)
    (hc : Cyclotomic.Exponents (algebraMap K A) ζ (s * t) c) (x : K) : c x = a x + b x := by
  by_cases hx : x = 0
  · rw [hx, ha.zero, hb.zero, hc.zero, add_zero]
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K A x) hℓ.out.pos
  have he := hc.eq_cast (a := (b x).val + (a x).val) hx hu (by
    rw [AlgEquiv.mul_apply, hb.ratio x u hu, map_mul, map_pow, ha.fix _ ha.prim.pow_eq_one,
      ha.ratio x u hu, pow_add, mul_assoc])
  rwa [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_comm] at he

variable [IsAlgClosure K A] {p : ℕ} [Fact p.Prime] [CharP A p]

/-- A closed subgroup fixing the ℓ-th roots of unity and satisfying
the expanding-pair criterion for all its nontrivial primary elements
fixes all ℓ-th roots of units at a *single* valuation of the base. -/
theorem common_valuation (ho : Odd ℓ) (hne : ℓ ≠ p)
    (H : Subgroup Gal(A/K)) (hc : IsClosed (H : Set Gal(A/K)))
    (hfix : ∀ t ∈ H, Fixes t ℓ)
    (hp : ∀ t ∈ H, IsPElement ℓ t → t ≠ 1 → ∃ σ q, PowerPair ℓ σ t q) :
    ∃ V : ValuationSubring K, ∀ x ∈ V.unitGroup,
      ∀ u : A, u ^ ℓ = algebraMap K A x → ∀ t ∈ H, t u = u := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CompactSpace Gal(A/K) := (separableGalois K A).symm.toHomeomorph.compactSpace
  have := neZero_cast A ((Nat.coprime_primes (Fact.out : p.Prime) hℓ.out).mpr hne.symm)
  obtain ⟨ζ, hζ⟩ := primitive_power (ℓ := ℓ) A 1
  rw [pow_one] at hζ
  choose f hf using fun s : H ↦
    exists_exponents (algebraMap K A) hζ (hfix s s.property) s.val.commutes
  let F (x : K) (s : H) := f s x
  have hF : IsLog F :=
    ⟨funext fun s ↦ (hf s).zero, fun x ↦ funext fun s ↦ ((hf s).log ho).neg x,
      fun {_ _} hx hy ↦ funext fun s ↦ ((hf s).log ho).mul hx hy⟩
  have hr : RigidSum F := rigidSum_family ho
    (fun x s t ↦ add_exponents (hf s) (hf t) (hf (s * t)) x)
    (fun s ↦ rigid_of_primary_pairs ho hne H hc hp s.property (hf s))
  obtain ⟨V, b, hb, hu, _⟩ := hr.valuation hF
  have hb' : b = 0 := by
    funext s
    have he : b s + b s = 0 := congrFun hb s
    rwa [← two_mul, mul_eq_zero, or_iff_right (two_ne_zero_of_odd ho)] at he
  refine ⟨V, fun x hx u he t ht ↦ ?_⟩
  exact ((hf ⟨t, ht⟩).zero_iff he).mp
    (congrFun ((hu x hx).elim id (·.trans hb')) ⟨t, ht⟩)

end Nyll.NeukirchUchida.Positive
