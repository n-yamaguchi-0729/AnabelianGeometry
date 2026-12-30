/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.CurveRadical
public import Nyll.NeukirchUchida.Positive.Rank.FlagCoordinates
public import Nyll.NeukirchUchida.Positive.Rank.FiniteResidueTransport

/-! # The obstruction to mapping higher-dimensional absolute groups to curve groups -/

public section

namespace Nyll.NeukirchUchida.Positive

universe u

variable {K A : Type u} {L B : Type*} [Field K] [Field A] [Field L] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {p ℓ : ℕ} [Fact p.Prime] [CharP K p] [CharP L p]
    [hℓ : Fact ℓ.Prime] {ζ : K} {ξ : L}

local notation "T₀" => separableClosure L B

omit [Fact p.Prime] [CharP K p] [CharP L p] in
private theorem transport_algebraic (hζ : IsPrimitiveRoot ζ ℓ) (hξ : IsPrimitiveRoot ξ ℓ)
    {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) {a b : K}
    (ha : x ^ ℓ = algebraMap K A a) (hb : y ^ ℓ = algebraMap K A b) :
    ∃ (u v : B) (c d : L), u ≠ 0 ∧ v ≠ 0 ∧ u ^ ℓ = algebraMap L B c ∧
      v ^ ℓ = algebraMap L B d ∧ ∀ (g : Gal(A/K)) (m n : ℤ),
        g (x ^ m * y ^ n) = x ^ m * y ^ n ↔ φ g (u ^ m * v ^ n) = u ^ m * v ^ n := by
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  obtain ⟨u, v, c, d, hu, hv, hc, hd, h⟩ :=
    transport_radicals (T := T₀) (L := L) (φ.trans (separableGalois L B)) hζ hξ hx hy ha hb
  let i := algebraMap T₀ B
  refine ⟨i u, i v, c, d, (map_ne_zero _).mpr hu, (map_ne_zero _).mpr hv, ?_, ?_, ?_⟩
  · rw [← map_pow, hc]
    rfl
  · rw [← map_pow, hd]
    rfl
  intro g m n
  rw [h, ← i.injective.eq_iff, ← map_zpow₀, ← map_zpow₀, ← map_mul]
  exact iff_of_eq (congrArg (fun z ↦ z = i (u ^ m * v ^ n))
    (separableGalois_apply L B (φ g) (u ^ m * v ^ n)))

variable {k : Type*} [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    (l : Type*) [Field l] [Finite l] [Algebra l L] [Algebra (RatFunc l) L]
    [IsScalarTower l (RatFunc l) L] [FunctionField l L]

include φ l in
/-- Two independent values at the same flag contradict the dependence
of the transported radicals on curve inertia. Both fields are assumed
to contain the auxiliary roots of unity at this stage. -/
theorem rank_obstruction (ho : Odd ℓ) (hne : ℓ ≠ p)
    (hζ : IsPrimitiveRoot ζ ℓ) (hξ : IsPrimitiveRoot ξ ℓ)
    {d : ℕ} (hd : Algebra.trdeg k K = ↑(d + 2 : ℕ)) : False := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have := neZero_cast K ((Nat.coprime_primes (Fact.out : p.Prime) hℓ.out).mpr hne.symm)
  obtain ⟨U, hU, a, b, ha, hb, hv⟩ := exists_flag_coordinates (A := A) hℓ.out.ne_zero hd
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K A a) hℓ.out.pos
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K A b) hℓ.out.pos
  have hx₀ : x ≠ 0 := by
    intro e
    rw [e, zero_pow hℓ.out.ne_zero] at hx
    exact (map_ne_zero _).mpr ha hx.symm
  have hy₀ : y ≠ 0 := by
    intro e
    rw [e, zero_pow hℓ.out.ne_zero] at hy
    exact (map_ne_zero _).mpr hb hy.symm
  obtain ⟨u, v, c, f, hu, hv', hc, hf, he⟩ := transport_algebraic φ hζ hξ hx₀ hy₀ hx hy
  have h₀ := hv 1 0 (Or.inl (by exact_mod_cast hℓ.out.not_dvd_one))
  rw [zpow_one, zpow_zero, mul_one] at h₀
  obtain ⟨t, ht, hp, hn⟩ := primary_moves_radical hζ h₀ hx
  obtain ⟨W, hw, hi⟩ := finite_residue_transport l φ ho hne t ht hp
    (fun h ↦ hn (by rw [h]; rfl))
  obtain ⟨i, j, hj, hg⟩ := curve_inertia_dependence l hw hu hv' hc hf
  have hxy : (x ^ i * y ^ j) ^ ℓ = algebraMap K A (a ^ i * b ^ j) := by
    rw [mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm i, zpow_mul, zpow_natCast, hx,
      ← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast, hy, map_mul,
      map_zpow₀, map_zpow₀]
  obtain ⟨s, hs, hs', hm⟩ := primary_moves_radical hζ (hv i j hj) hxy
  obtain ⟨w, hw', hw''⟩ := hi s hs hs' (fun h ↦ hm (by rw [h]; rfl))
  exact hm ((he s.val i j).mpr (hw'' ▸ hg w hw'))

end Nyll.NeukirchUchida.Positive
