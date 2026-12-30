/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.KummerTheory.PrimePowerClassRigidity
public import Mathlib.Data.Fintype.EquivFin

/-!
# Cyclotomic coordinate recovery from the actual finite power classes

The permutation of the nontrivial roots is constructed from the original map; it is not an
additional input. The remaining passage from continuous adic H¹ to these finite power-class
equalities is separate.
-/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.KummerTheory

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
/-- An injective map preserving the roots and fixing one permutes their nontrivial
primitive-root coordinates. -/
theorem exists_primitiveRoot_complement_permutation
    {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ (n + 1))
    (f : K → K) (hroot : ∀ z : K, z ^ (n + 1) = 1 → f z ^ (n + 1) = 1)
    (hf : Set.InjOn f {z : K | z ^ (n + 1) = 1}) (hf1 : f 1 = 1) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      ζ ^ ((σ i).val + 1) = f (ζ ^ (i.val + 1)) := by
  classical
  have hpow (i : Fin n) : (ζ ^ (i.val + 1)) ^ (n + 1) = 1 := by
    rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  have hone : (1 : K) ^ (n + 1) = 1 := one_pow _
  have hex (i : Fin n) : ∃ j : Fin n, ζ ^ (j.val + 1) = f (ζ ^ (i.val + 1)) := by
    obtain ⟨j, hj, hjf⟩ := hζ.eq_pow_of_pow_eq_one (hroot _ (hpow i))
    have hj0 : j ≠ 0 := by
      intro hjzero
      have heq : f (ζ ^ (i.val + 1)) = f 1 := by
        rw [hf1, ← hjf, hjzero, pow_zero]
      have hz := hf (hpow i) hone heq
      exact hζ.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero _) (Nat.succ_lt_succ i.isLt) hz
    refine ⟨⟨j - 1, by omega⟩, ?_⟩
    simpa only [Nat.sub_one_add_one hj0] using hjf
  choose σ hσ using hex
  have hinj : Function.Injective σ := by
    intro i j hij
    have hfi : f (ζ ^ (i.val + 1)) = f (ζ ^ (j.val + 1)) := by
      rw [← hσ i, ← hσ j, hij]
    have hpowers := hf (hpow i) (hpow j) hfi
    have hv := hζ.pow_inj (Nat.succ_lt_succ i.isLt) (Nat.succ_lt_succ j.isLt) hpowers
    exact Fin.ext (Nat.succ.inj hv)
  exact ⟨Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hinj, rfl⟩), hσ⟩

/-- The finite power-class version of the cyclotomic recovery lemma, with the root
permutation supplied from the original injection and the original adic exponent. -/
theorem coordinate_recovery_of_finitePowerClasses
    {p : ℕ} [Fact p.Prime] (hfg : Field.FG K)
    (n : ℕ) (hm : 2 < p ^ n) {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (E : Set K) (hE : ∀ z : K, z ^ (p ^ n) = 1 → z ∈ E)
    (f : K → K) (hf : Set.InjOn f E)
    (u : ℤ_[p])
    (hroot : ∀ z : K, z ^ (p ^ n) = 1 →
      f z = z ^ (PadicInt.toZModPow n u).val)
    (hclass : ∀ (a : K) (_ : a ∈ E) (z : K) (_ : z ^ (p ^ n) = 1)
      (haz : a ≠ z) (hz0 : z ≠ 0) (hfz0 : f z ≠ 0) (hfaz : f a ≠ f z) (j : ℕ),
      finitePowerClass (p ^ j) (affineComplementUnit (f a) (f z) hfz0 hfaz) =
        finitePowerClass (p ^ j) (affineComplementUnit a z hz0 haz) ^
          ((PadicInt.toZModPow j u).val : ℤ)) :
    u = 1 ∧ ∀ a ∈ E, f a = a := by
  classical
  have hp : p.Prime := Fact.out
  have hm0 : p ^ n ≠ 0 := pow_ne_zero _ hp.ne_zero
  let : NeZero (p ^ n) := ⟨hm0⟩
  have hf1 : f 1 = 1 := (hroot 1 (one_pow _)).trans (one_pow _)
  have hfroots (z : K) (hz : z ^ (p ^ n) = 1) : f z ^ (p ^ n) = 1 := by
    rw [hroot z hz, pow_right_comm, hz, one_pow]
  have hfinj : Set.InjOn f {z : K | z ^ (p ^ n) = 1} :=
    fun _ hx _ hy hxy => hf (hE _ hx) (hE _ hy) hxy
  have hs : p ^ n - 1 + 1 = p ^ n := Nat.sub_one_add_one hm0
  have hζ' : IsPrimitiveRoot ζ (p ^ n - 1 + 1) := hs.symm ▸ hζ
  obtain ⟨σ, hσ⟩ := exists_primitiveRoot_complement_permutation hζ' f
    (by simpa only [hs] using hfroots)
    (by simpa only [hs] using hfinj) hf1
  have hu : u = 1 := by
    apply padic_eq_one_of_primitiveRootComplement_classes hfg (by omega) hζ' σ u
      (fun j => ((PadicInt.toZModPow j u).val : ℤ))
      (fun j => by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
    intro j i
    have hi : (ζ ^ (i.val + 1)) ^ (p ^ n) = 1 := by
      rw [pow_right_comm, hζ.pow_eq_one, one_pow]
    have hi1 : ζ ^ (i.val + 1) ≠ 1 :=
      hζ'.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero _) (Nat.succ_lt_succ i.isLt)
    have hfi1 : f (ζ ^ (i.val + 1)) ≠ f 1 :=
      fun h => hi1 (hf (hE _ hi) (hE _ (one_pow _)) h)
    have hfone : f 1 ≠ 0 := by rw [hf1]; exact one_ne_zero
    have H := hclass _ (hE _ hi) 1 (one_pow _) hi1 one_ne_zero hfone hfi1 j
    have hleft : affineComplementUnit (f (ζ ^ (i.val + 1))) (f 1) hfone hfi1 =
        primitiveRootComplementUnit hζ' (σ i) := by
      apply Units.ext
      change 1 - f (ζ ^ (i.val + 1)) / f 1 = 1 - ζ ^ ((σ i).val + 1)
      rw [hf1, div_one, hσ]
    have hright : affineComplementUnit (ζ ^ (i.val + 1)) 1 one_ne_zero hi1 =
        primitiveRootComplementUnit hζ' i := by
      apply Units.ext
      exact congrArg (1 - ·) (div_one _)
    rw [hleft, hright] at H
    exact H
  refine ⟨hu, ?_⟩
  have hfix (z : K) (hz : z ^ (p ^ n) = 1) : f z = z := by
    rw [hroot z hz, hu, map_one, ZMod.val_one'' (by omega), pow_one]
  intro a ha
  by_cases haroot : a ^ (p ^ n) = 1
  · exact hfix a haroot
  have hanchors (z : K) (hz : z ∈ ({1, ζ, ζ ^ 2} : Set K)) : z ^ (p ^ n) = 1 := by
    rcases hz with rfl | rfl | rfl
    · exact one_pow _
    · exact hζ.pow_eq_one
    · rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  have hane (z : K) (hz : z ∈ ({1, ζ, ζ ^ 2} : Set K)) : a ≠ z := by
    intro h; exact haroot (h.symm ▸ hanchors z hz)
  have hfane (z : K) (hz : z ∈ ({1, ζ, ζ ^ 2} : Set K)) : f a ≠ z := by
    intro h
    exact hane z hz (hf ha (hE z (hanchors z hz)) (h.trans (hfix z (hanchors z hz)).symm))
  apply (eq_of_finitePowerClass_primitiveRoot_anchor_complements hfg hm hζ hane hfane ?_).symm
  intro z hz hz0 j
  have hfz0 : f z ≠ 0 := by rw [hfix z (hanchors z hz)]; exact hz0
  have hfaz : f a ≠ f z := fun h => hane z hz (hf ha (hE z (hanchors z hz)) h)
  have H := hclass a ha z (hanchors z hz) (hane z hz) hz0 hfz0 hfaz j
  have hunit : affineComplementUnit (f a) (f z) hfz0 hfaz =
      affineComplementUnit (f a) z hz0 (hfane z hz) := by
    apply Units.ext
    change 1 - f a / f z = 1 - f a / z
    rw [hfix z (hanchors z hz)]
  rw [hunit] at H
  have hexp : (((PadicInt.toZModPow j u).val : ℤ) : ZMod (p ^ j)) = (1 : ℤ) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hu, map_one, Int.cast_one]
  rw [finitePowerClass_zpow_eq_of_zmod_eq _ _ hexp, zpow_one] at H
  exact H

end AnabelianGeometry.KummerTheory
