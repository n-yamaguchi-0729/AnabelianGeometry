/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.LocalShape.Basic
public import Nyll.NeukirchUchida.LocalShape.Wild
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Large quotients of a finite decomposition subgroup

At a finite Galois level, residue and tame characters have cyclic images.
The wild kernel is therefore detected by any elementary abelian quotient
of rank three. Its normality puts it inside every subgroup whose index is
prime to the residue characteristic.
-/

public section

open scoped Pointwise

namespace Nyll.NeukirchUchida.LocalShape

variable {G R C : Type*} [Group G] [CommRing R] [Group C] {p r : ℕ} [Fact p.Prime]

/-- A normal p-subgroup fixes every coset whenever the index is prime to p. -/
theorem le_of_normal_pGroup {W : Subgroup G} [W.Normal] (hW : IsPGroup p W)
    {U : Subgroup G} (hU : ¬p ∣ U.index) : W ≤ U := by
  obtain ⟨⟨g⟩, hg⟩ := hW.nonempty_fixed_point_of_prime_not_dvd_card (G ⧸ U) hU
  intro x hx
  have e : (↑g : G ⧸ U) = ↑(g * x * g⁻¹ * g) :=
    (hg ⟨_, Subgroup.Normal.conj_mem x hx g⟩).symm
  rwa [inv_mul_cancel_right, QuotientGroup.eq, inv_mul_cancel_left] at e

/-- A nonzero image of a primary subgroup in an elementary abelian quotient
identifies the two primes. -/
theorem prime_eq_of_detected [Fact r.Prime] (f : G →* (Fin 3 → Multiplicative (ZMod p)))
    {W : Subgroup G} (hW : IsPGroup r W) {x : G} (hx : x ∈ W) (hne : f x ≠ 1) : p = r := by
  have hp : p.Prime := Fact.out
  have he : f x ^ p = 1 := by
    ext i
    change p • (f x i).toAdd = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have ho : orderOf (f x) = p :=
    ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one he)).resolve_left
      (mt orderOf_eq_one_iff.mp hne)
  obtain ⟨i, hi⟩ := hW ⟨x, hx⟩
  have e : f x ^ (r ^ i) = 1 := by
    rw [← map_pow, show x ^ (r ^ i) = 1 from congrArg Subtype.val hi, map_one]
  have hd := orderOf_dvd_of_pow_eq_one e
  rw [ho] at hd
  exact (Nat.prime_dvd_prime_iff_eq hp Fact.out).mp (hp.dvd_of_dvd_pow hd)

variable [MulSemiringAction G R] {P : Ideal R}

private theorem normal_wild (hs : ∀ g : G, g • P = P)
    (q : G →* C) (χ : q.ker →* (R ⧸ P)ˣ)
    (hχ : ∀ g, χ g = 1 ↔ ∀ x ∈ P, g • x - x ∈ P ^ 2) :
    (χ.ker.map q.ker.subtype).Normal := by
  constructor
  rintro _ ⟨g, hg, rfl⟩ σ
  have hc : σ * g.val * σ⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp g.property,
      mul_one, mul_inv_cancel]
  refine ⟨⟨_, hc⟩, (hχ _).mpr ?_, rfl⟩
  intro x hx
  have hx' : σ⁻¹ • x ∈ P := hs σ⁻¹ ▸ Ideal.smul_mem_pointwise_smul σ⁻¹ x P hx
  have h := smul_mem_pow (hs σ) ((hχ g).mp hg _ hx')
  change (σ * g.val * σ⁻¹) • x - x ∈ P ^ 2
  rw [mul_smul, mul_smul]
  rw [smul_sub, smul_inv_smul] at h
  exact h

/-- The finite-level test with a cyclic residue character and an ideal of a
Dedekind domain. -/
theorem finite_large [Finite G] [FaithfulSMul G R] [IsCyclic C] [IsDedekindDomain R]
    [P.IsPrime] [Finite (R ⧸ P)] [Fact r.Prime] [CharP (R ⧸ P) r]
    (hP : P ≠ ⊥) (hs : ∀ g : G, g • P = P) (q : G →* C)
    (hI : ∀ (g : q.ker) (x : R), g • x - x ∈ P)
    (f : G →* (Fin 3 → Multiplicative (ZMod p))) (hf : Function.Surjective f) :
    p = r ∧ ∃ x : G, f x ≠ 1 ∧ ∀ U : Subgroup G, ¬p ∣ U.index → x ∈ U := by
  obtain ⟨χ, hχ⟩ := exists_tame hP hI
  let W := χ.ker.map q.ker.subtype
  have : W.Normal := normal_wild hs q χ hχ
  have hW : IsPGroup r W :=
    (wild_isPGroup hP hI χ.ker (fun g hg ↦ (hχ g).mp hg)).map q.ker.subtype
  obtain ⟨x, hx, hne⟩ := exists_ne_one_of_cyclic f hf q χ
  have hx' : x.val ∈ W := ⟨x, hx, rfl⟩
  have he := prime_eq_of_detected f hW hx' hne
  exact ⟨he, x.val, hne, fun _ hu ↦ le_of_normal_pGroup hW (he ▸ hu) hx'⟩

end Nyll.NeukirchUchida.LocalShape
