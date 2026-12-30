/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Rigid
public import Nyll.NeukirchUchida.Horizontal.Prolongation

/-! # A valuation detecting the Kummer character of the second element -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {σ τ : Gal(A/K)}
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

open Rigid

private theorem two_ne_zero (ho : Odd ℓ) : (2 : ZMod ℓ) ≠ 0 := by
  have hn : ℓ ≠ 2 := fun e ↦ (by decide : ¬Odd 2) (e ▸ ho)
  simpa only [Nat.cast_ofNat] using (show ((2 : ℕ) : ZMod ℓ) ≠ 0 by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ hn ((Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_two).mp hd))

variable {q p : ℕ} [Fact p.Prime] [CharP A p] [NeZero (ℓ : A)]
    [IsAlgClosure K A] [CompactSpace Gal(A/K)]

/-- There is a valuation at which every unit whose ℓ-th power is fixed
is itself fixed. The valuation is initially constructed on the fixed field. -/
theorem PowerPair.unit_valuation (h : PowerPair ℓ σ τ q) (ho : Odd ℓ) (hne : ℓ ≠ p) :
    ∃ U : ValuationSubring A, ∀ z : A, U.valuation z = 1 → τ (z ^ ℓ) = z ^ ℓ → τ z = z := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  let E := τ.toRingEquiv.toRingHom.eqLocusField (RingHom.id _)
  have hE (x : A) : x ∈ E ↔ τ x = x := Iff.rfl
  obtain ⟨ζ, hζ⟩ := primitive_power (ℓ := ℓ) A 1
  rw [pow_one] at hζ
  obtain ⟨f, hf⟩ := exists_exponents E.subtype hζ (h.primary.fixes_prime hℓ.out)
    (fun x ↦ (hE x).mp x.property)
  obtain ⟨O, t, ht, hu, -⟩ := (h.rigid ho hne hE hf).valuation (hf.log ho)
  rw [← two_mul, mul_eq_zero, or_iff_right (two_ne_zero ho)] at ht
  obtain ⟨U, hU⟩ := Horizontal.prolong (A := A) O
  refine ⟨U, fun z hz he ↦ ?_⟩
  let x : E := ⟨z ^ ℓ, (hE _).mpr he⟩
  have hx : O.valuation x = 1 := by
    rw [← hU]
    apply (U.valuation_comap_isEquiv (algebraMap E A)).eq_one_iff_eq_one.mp
    change U.valuation (z ^ ℓ) = 1
    rw [map_pow, hz, one_pow]
  have hx' : x ≠ 0 := O.valuation.ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  let a := Units.mk0 x hx'
  have ha : a ∈ O.unitGroup := (O.mem_unitGroup_iff a).mpr hx
  exact (hf.zero_iff (x := x) (u := z) rfl).mp ((hu a ha).elim id (·.trans ht))

end Nyll.NeukirchUchida.Positive
