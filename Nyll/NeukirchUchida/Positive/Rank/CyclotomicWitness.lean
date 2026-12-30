/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.InertiaUnits
public import Nyll.NeukirchUchida.Positive.Rank.InertiaRadical
import Mathlib.GroupTheory.GroupAction.Period

/-! # A cyclotomic obstruction to movement of prime radicals -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing Nyll.NeukirchUchida.Cyclotomic
open RamificationTheory.HilbertRamification.ValuationSubring

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {U : ValuationSubring A} {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

private theorem moving_primary {z : B} (g : U.decompositionSubgroup K)
    (hg : g ∈ U.inertiaSubgroup K) (hm : φ g.val z ≠ z) (he : (φ g.val ^ ℓ) z = z) :
    ∃ t ∈ U.inertiaSubgroup K, IsPElement ℓ t.val ∧ φ t.val z ≠ z := by
  have : CompactSpace Gal(A/K) := (separableGalois K A).symm.toHomeomorph.compactSpace
  let J : OpenSubgroup Gal(A/K) :=
    ⟨(MulAction.stabilizer Gal(B/L) z).comap φ.toMulEquiv.toMonoidHom,
      (stabilizer_isOpen_of_isIntegral (K := L) z).preimage φ.continuous_toFun⟩
  have hd (n : ℕ) (hn : g.val ^ n ∈ J) : ℓ ∣ n := by
    have hp : MulAction.period (φ g.val) z ∣ ℓ := MulAction.pow_smul_eq_iff_period_dvd.mp he
    have hper : MulAction.period (φ g.val) z = ℓ :=
      ((Nat.dvd_prime hℓ.out).mp hp).resolve_left (mt MulAction.period_eq_one_iff.mp hm)
    change φ (g.val ^ n) z = z at hn
    rw [map_pow] at hn
    rw [← hper]
    exact MulAction.pow_smul_eq_iff_period_dvd.mp hn
  obtain ⟨_, ⟨t, hi, rfl⟩, ht, hn⟩ := Rigid.exists_primary_outside hℓ.out
    (inertiaGroupInAut_isClosed K U) (show g.val ∈ inertiaGroupInAut K U from ⟨g, hg, rfl⟩) J hd
  exact ⟨t, hi, ht, hn⟩

variable {p : ℕ} [Fact p.Prime] [CharP K p] [NeZero (ℓ : B)]
    [Finite (ResidueField (U.comap (algebraMap K A)))] {ξ : L}

/-- If transported inertia moves a prime radical, a conjugator and
a primary inertia element separate this radical from a cyclotomic one.
Both actions preserve both prime powers. -/
theorem cyclotomic_witness (ho : Odd ℓ) (hne : ℓ ≠ p) (hξ : IsPrimitiveRoot ξ ℓ)
    {z : B} (hz : ∀ r : Gal(B/L), r (z ^ ℓ) = z ^ ℓ)
    (g : U.decompositionSubgroup K) (hg : g ∈ U.inertiaSubgroup K) (hm : φ g.val z ≠ z) :
    ∃ s t : U.decompositionSubgroup K, ∃ n : ℕ, ∃ w : B, w ^ ℓ ^ n = 1 ∧
      φ s.val (w ^ ℓ) = w ^ ℓ ∧ φ s.val w ≠ w ∧ φ t.val w = w ∧ φ t.val z ≠ z := by
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have hz₀ : z ≠ 0 := fun e ↦ hm (by rw [e, map_zero])
  have h : (φ g.val z / z) ^ ℓ = 1 := by
    rw [div_pow, ← map_pow, hz, div_self (pow_ne_zero _ hz₀)]
  have hf := (fixed_coordinates (A := B) hξ).2 (φ g.val) _ h
  have he : (φ g.val ^ ℓ) z = z := by
    rw [pow_apply_of_fixed_ratio (div_mul_cancel₀ (φ g.val z) hz₀).symm hf, h, one_mul]
  obtain ⟨t, hi, ht, hm'⟩ := moving_primary φ g hg hm he
  have ht₀ : t.val ≠ 1 := fun e ↦ hm' (by rw [e, map_one, AlgEquiv.one_apply])
  obtain ⟨s, q, hq⟩ := exists_pair_of_finite_residue hne t hi ht ht₀
  obtain ⟨n, w, hw, hs, hn⟩ := first_moved ((hq.map φ).moves ho (hz _) (hz _) hm')
  have hw' : w ^ ℓ ^ (n + 1) = 1 := by rw [pow_succ', pow_mul, hw]
  exact ⟨s, t, n + 1, w, hw', hs, hn, (hq.map φ).fixes ho _ _ hw', hm'⟩

end Nyll.NeukirchUchida.Positive
