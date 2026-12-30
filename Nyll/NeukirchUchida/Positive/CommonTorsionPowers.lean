/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DecompositionDensity
public import Nyll.NeukirchUchida.Positive.Rank.TorsionFrobenius
public import Nyll.NeukirchUchida.Cyclotomic.Transfer

/-! # Intrinsic cyclotomic action over finite fields -/

public section

universe u

open Nyll.NeukirchUchida.Cyclotomic Nyll.NeukirchUchida.KummerMap

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

include k l in
/-- Every nonempty open set contains an automorphism acting on all torsion
elements on both sides by the same positive integral power. -/
theorem exists_common_torsion_power_mem_open {O : Set Gal(A/K)} (ho : IsOpen O)
    (h : O.Nonempty) : ∃ s ∈ O, ∃ q : ℕ, 0 < q ∧
      (∀ {n : ℕ}, 0 < n → ∀ x : A, x ^ n = 1 → s x = x ^ q) ∧
      (∀ {n : ℕ}, 0 < n → ∀ y : B, y ^ n = 1 → φ s y = y ^ q) := by
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k K)
  obtain ⟨U, hu, g, hg⟩ := exists_full_decomposition_mem_open k hd ho h
  exact full_torsion_frobenius k l φ hd hu ho g hg

include k l in
/-- At every positive level, the two actions of a specified automorphism
on roots of unity are given by a common exponent. This includes levels
divisible by the characteristic. -/
theorem common_torsion_power (g : Gal(A/K)) {n : ℕ} (hn : 0 < n) :
    ∃ q : ℕ, 0 < q ∧ (∀ x : A, x ^ n = 1 → g x = x ^ q) ∧
      ∀ y : B, y ^ n = 1 → φ g y = y ^ q := by
  have : NeZero n := ⟨hn.ne'⟩
  let H := rootStabilizer K A n
  let J := rootStabilizer L B n
  let O := {s : Gal(A/K) | g⁻¹ * s ∈ H} ∩ {s | (φ g)⁻¹ * φ s ∈ J}
  have ho : IsOpen O := (H.isOpen.preimage (continuous_const.mul continuous_id)).inter
    (J.isOpen.preimage (continuous_const.mul (map_continuous φ)))
  have hg : g ∈ O := by
    change g⁻¹ * g ∈ H ∧ (φ g)⁻¹ * φ g ∈ J
    rw [inv_mul_cancel, inv_mul_cancel]
    exact ⟨H.one_mem, J.one_mem⟩
  obtain ⟨s, ⟨hs, ht⟩, q, hq, ha, hb⟩ :=
    exists_common_torsion_power_mem_open k l φ ho ⟨g, hg⟩
  refine ⟨q, hq, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have he : g.symm (s x) = x := mem_rootStabilizer.mp hs x hx
    exact (g.symm_apply_eq.mp he).symm.trans (ha hn x hx)
  · have he : (φ g).symm (φ s y) = y := mem_rootStabilizer.mp ht y hy
    exact ((φ g).symm_apply_eq.mp he).symm.trans (hb hn y hy)

private theorem power_on_roots {F E : Type*} [Field F] [Field E] [Algebra F E]
    (g : Gal(E/F)) {n q : ℕ} (h : ∀ x : E, x ^ n = 1 → g x = x ^ q)
    (ζ : rootsOfUnity n E) : restrictRootsOfUnity g n ζ = ζ ^ q := by
  apply rootsOfUnity.coe_injective
  change g ζ.val.val = ((ζ.val ^ q : Eˣ) : E)
  rw [Units.val_pow_eq_pow_val]
  exact h _ ((mem_rootsOfUnity' _ _).mp ζ.property)

include k l in
/-- Every choice of coefficient isomorphism is equivariant. In particular
the same identification works on every open subgroup. -/
theorem roots_equivariant (H : OpenSubgroup Gal(A/K)) {n : ℕ} (hn : 0 < n)
    (χ : rootsOfUnity n B ≃* rootsOfUnity n A) : Equivariant φ H χ := by
  intro g _ ζ
  obtain ⟨q, -, ha, hb⟩ := common_torsion_power k l φ g hn
  rw [power_on_roots (φ g) hb, power_on_roots g ha, map_pow]

end Nyll.NeukirchUchida.Positive
