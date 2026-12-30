/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorFamily
public import Nyll.NeukirchUchida.Positive.Rank.GeometricRatioBound
public import Nyll.NeukirchUchida.Positive.Rank.LimitGonality
public import Nyll.NeukirchUchida.Positive.Rank.TranslateFamily

/-! # Constant specialization at a persistent pole in characteristic p -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IntermediateField IsLocalRing Module
open scoped Horizontal
open Horizontal (fiberConstants limitRing unit_at_iff)

variable {ι K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    {d : ℕ} {U : ι → ValuationSubring A} {u : Ultrafilter ι}
    (P : ∀ i, DivisorMatch φ (U i) p d)

local notation "Z" => (fun i ↦ DivisorMatch.place (P i))

/-- A uniform gonality bound forces each transported coordinate to be
algebraic over the relative constants. We translate in the algebraic
closure of the prime field to obtain arbitrarily many distinct tests. -/
theorem specializes_of_gonality (F : IntermediateField (ZMod p) L)
    (ha : Algebra.IsAlgebraic (ResidueField ((limitRing u Z).comap (algebraMap F L)))
      (ResidueField (limitRing u Z))) (m : ℕ)
    (hg : ∀ᶠ i in u, ∃ z : ResidueField (Z i), Transcendental (fiberConstants F (Z i)) z ∧
        FiniteDimensional (fiberConstants F (Z i))⟮z⟯ (ResidueField (Z i)) ∧
        finrank (fiberConstants F (Z i))⟮z⟯ (ResidueField (Z i)) ≤ m)
    (t : K) (ht : ∀ᶠ i in u, algebraMap K A t ∈ U i) :
    ∀ᶠ i in u, (P i).specializes F t := by
  by_contra he
  let _ := ((algebraMap K A).comp (algebraMap (ZMod p) K)).toAlgebra
  let _ := ((algebraMap L B).comp (algebraMap (ZMod p) L)).toAlgebra
  have : IsScalarTower (ZMod p) K A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (ZMod p) L B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨ℓ, h, hℓ⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hne : ℓ ≠ p := by omega
  obtain ⟨f, hf⟩ := exists_geometric_transport φ p ℓ hne
  obtain ⟨c, hc⟩ := constant_ratio_sequence F (fun i ↦ (P i).W) ha f t
  let r := 3 * ℓ * m + 1
  have hi := eventually_all.mpr fun j : Fin r ↦ hc (j.val + 1)
  obtain ⟨i, ⟨ht', hn⟩, hgi, hci⟩ :=
    ((ht.and (Ultrafilter.eventually_not.mpr he)).and (hg.and hi)).exists
  have hcop := (Nat.coprime_primes (Fact.out (p := p.Prime)) hℓ).mpr hne.symm
  let a (j : Fin r) := c (j.val + 1)
  have hinj : Function.Injective a := fun _ _ e ↦ Fin.ext (Nat.succ.inj (c.injective e))
  have hne' (j : Fin r) : a j ≠ c 0 := c.injective.ne (Nat.succ_ne_zero _)
  apply Nat.not_succ_le_self (3 * ℓ * m)
  rw [← Fintype.card_fin (Nat.succ (3 * ℓ * m))]
  refine (P i).geometric_ratio_bound F ht' hn hgi hℓ.one_lt hcop hinj hne' ?_
  intro j
  obtain ⟨x, y, hx, hxy, hy, uy, halg⟩ := hci j
  dsimp only [a]
  rw [← hx]
  intro h ux
  obtain ⟨s, -, hs⟩ := hf (P i)
  obtain ⟨z, hz, hze⟩ := hs x y hxy h hy ux uy
  let _ := fibreAlgebra F (P i).W
  exact ⟨_, halg.pow s, pow_ne_zero _ ((residue_ne_zero_iff_isUnit _).mpr uy), z, hz, hze⟩

/-- A persistent pole supplies a coefficient field of positive
relative dimension in which all transported coordinates specialize
to algebraic constants. -/
theorem constants_at_pole
    (he : ∀ x : Kˣ, ∀ᶠ i in u, x ∈ ((U i).comap (algebraMap K A)).unitGroup)
    {x : L} (hp : ∀ᶠ i in u, x ∉ Z i) :
    ∃ F : IntermediateField (ZMod p) L,
      (∀ t : K, ∀ᶠ i in u, (P i).specializes F t) ∧
      ∀ᶠ i in u, ∃ z : ResidueField (Z i), Transcendental (fiberConstants F (Z i)) z := by
  obtain ⟨F, ha, m, hm⟩ := gonality_at_pole p Z (fun i ↦ (P i).right) (escape_places P he) hp
  refine ⟨F, fun t ↦ specializes_of_gonality p P F ha m hm t ?_, ?_⟩
  · by_cases ht : t = 0
    · subst t
      exact Eventually.of_forall fun i ↦ ((U i).comap (algebraMap K A)).zero_mem
    exact (he (Units.mk0 _ ht)).mono fun _ h ↦ (unit_at_iff.mp h).1
  exact hm.mono fun _ ⟨z, hz, _⟩ ↦ ⟨z, hz⟩

end Nyll.NeukirchUchida.Positive
