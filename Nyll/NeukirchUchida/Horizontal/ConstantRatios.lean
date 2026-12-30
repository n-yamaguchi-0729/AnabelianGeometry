/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.DivisorFamily

/-! # A uniform bound forces every fixed coordinate to specialize to a constant -/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing ValuationSubring IntermediateField Module

variable {ι K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {d : ℕ}
    {U : ι → ValuationSubring A} {u : Ultrafilter ι}

variable [CharZero L] (P : ∀ i, DivisorMatch φ (U i) d)

private theorem fixed_translate (F : IntermediateField ℚ L) {T : ValuationSubring A}
    (p : DivisorMatch φ T d) {t : K} (ht : t ∈ T.comap (algebraMap K A))
    (h : p.base.symm (residue _ ⟨t, ht⟩) ∉ fiberConstants F p.place)
    (n : ℕ) : t - n ≠ 0 := by
  intro he
  apply h
  have hx : (⟨t, ht⟩ : T.comap (algebraMap K A)) = n := by
    apply Subtype.ext
    exact (sub_eq_zero.mp he).trans (map_natCast (T.comap (algebraMap K A)).subtype n).symm
  rw [hx, map_natCast, map_natCast]
  exact IntermediateField.natCast_mem _ _

/-- Specializing a coordinate and transporting the result to the matched
residue field lands in the relative field of constants. -/
def DivisorMatch.specializes {T : ValuationSubring A} (p : DivisorMatch φ T d)
    (F : IntermediateField ℚ L) (t : K) : Prop :=
  ∃ ht : t ∈ T.comap (algebraMap K A),
    p.base.symm (residue _ ⟨t, ht⟩) ∈ fiberConstants F p.place

variable [CharZero K] [IsAlgClosure K A] [IsAlgClosure L B] [FinTrdeg ℚ L]

local notation "Z" => (fun i ↦ DivisorMatch.place (P i))

include P in
theorem specializes_of_gonality
    (F : IntermediateField ℚ L)
    (ha : Algebra.IsAlgebraic (ResidueField ((limitRing u Z).comap (algebraMap F L)))
      (ResidueField (limitRing u Z))) (m : ℕ)
    (hg : ∀ᶠ i in u, ∃ z : ResidueField (Z i), Transcendental (fiberConstants F (Z i)) z ∧
        FiniteDimensional (fiberConstants F (Z i))⟮z⟯ (ResidueField (Z i)) ∧
        finrank (fiberConstants F (Z i))⟮z⟯ (ResidueField (Z i)) ≤ m)
    (t : K) (ht : ∀ᶠ i in u, t ∈ (U i).comap (algebraMap K A)) :
    ∀ᶠ i in u, (P i).specializes F t := by
  by_contra he
  have hh := ht.and (Ultrafilter.eventually_not.mpr he)
  obtain ⟨j, hj, h⟩ := hh.exists
  let x (n : ℕ) := Units.mk0 (t - n) (fixed_translate F (P j) hj (fun a ↦ h ⟨hj, a⟩) n)
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  let χ := KummerMap.squareRoots B A
  choose y hy using fun n ↦ exists_squarePair_right φ χ (x n)
  have : ∀ i, CharZero (ResidueField (Z i)) := fun i ↦ (P i).char
  have := limit_charZero u Z
  obtain ⟨f, hf⟩ := even_subsequence (limitRing u Z) y
  unfold EvenAt at hf
  choose a hu using hf
  let b (n : ℕ) := (y (f n) / y (f 0)) * a n ^ 2
  let r := 8 * m + 1
  have hc : ∀ᶠ i in u, ∀ l : Fin r, ∃ v : Z i, (v : L) = b (l.val + 1) ∧ IsUnit v ∧
      residue _ v ∈ fiberConstants F (Z i) := eventually_all.mpr fun l ↦
    constant_of_limit_unit Z F ha (hu _)
  obtain ⟨i, ⟨hi, hn⟩, hgi, hci⟩ := (hh.and (hg.and hc)).exists
  have htr : Transcendental (fiberConstants F (Z i)) ((P i).base.symm (residue _ ⟨t, hi⟩)) :=
    fun h' ↦ hn ⟨hi, mem_algebraicClosure_iff.mpr (h'.restrictScalars _)⟩
  let n (l : Fin r) := f (l.val + 1)
  have hinj : Function.Injective n := fun _ _ e ↦ Fin.ext (Nat.succ.inj (f.injective e))
  have hne (l : Fin r) : n l ≠ f 0 := f.injective.ne (Nat.succ_ne_zero _)
  apply (Nat.not_succ_le_self (8 * m))
  apply (P i).ratio_bound (χ := χ) F ⟨t, hi⟩ htr hgi hinj hne
  intro l
  refine ⟨x (n l) / x (f 0), b (l.val + 1), ?_, ((hy _).div (hy _)).mul_sq _, hci l⟩
  exact Units.val_div_eq_div_val _ _

variable [Algebra.EssFiniteType ℚ L]

/-- At a persistent pole every fixed source coordinate reduces to a
relative constant, although the matched residue fields have positive
transcendence degree over those constants. -/
theorem constants_at_pole (hd : Algebra.trdeg ℚ L = ↑(d + 1))
    (he : ∀ x : Kˣ, ∀ᶠ i in u, x ∈ ((U i).comap (algebraMap K A)).unitGroup)
    {x : L} (hp : ∀ᶠ i in u, x ∉ Z i) :
    ∃ F : IntermediateField ℚ L,
      (∀ t : K, ∀ᶠ i in u, (P i).specializes F t) ∧
      ∀ᶠ i in u, ∃ z : ResidueField (Z i), Transcendental (fiberConstants F (Z i)) z := by
  have : ∀ i, CharZero (ResidueField (Z i)) := fun i ↦ (P i).char
  have hv (i) : Algebra.trdeg ℚ (ResidueField (Z i)) + 1 = Algebra.trdeg ℚ L := by
    rw [(P i).degree, hd, Nat.cast_succ]
  obtain ⟨F, ha, m, hm⟩ := gonality_at_pole Z hv (escape_places P he) hp
  refine ⟨F, fun t ↦ specializes_of_gonality P F ha m hm t ?_, ?_⟩
  · by_cases ht : t = 0
    · subst t
      exact Eventually.of_forall fun i ↦ ((U i).comap (algebraMap K A)).zero_mem
    exact (he (Units.mk0 _ ht)).mono fun _ h ↦ (unit_at_iff.mp h).1
  exact hm.mono fun _ ⟨z, hz, _⟩ ↦ ⟨z, hz⟩

end Nyll.NeukirchUchida.Horizontal
