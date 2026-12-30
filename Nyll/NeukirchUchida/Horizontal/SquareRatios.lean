/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.SquareSpecialization
public import Nyll.NeukirchUchida.Gonality.Ratios
public import Nyll.NeukirchUchida.Horizontal.LimitGonality

/-! # Comparing ratios of specialized coordinates -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing IntermediateField Module

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {U : ValuationSubring A} {d : ℕ} {χ : rootsOfUnity 2 B ≃* rootsOfUnity 2 A}

private theorem reduced_ratio {V : ValuationSubring K} (a : V)
    {D : Type*} [Field D] (e : ResidueField V ≃+* D) (n m : ℕ)
    (h : e (residue V a) - m ≠ 0) :
    ∃ b : V, (b : K) = ((a : K) - n) / ((a : K) - m) ∧
      e (residue V b) = (e (residue V a) - n) / (e (residue V a) - m) := by
  have hu : IsUnit (a - m) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    apply (map_ne_zero e).mp
    rwa [map_sub, map_natCast, map_sub, map_natCast]
  let b := (a - n) * (hu.unit⁻¹ : Vˣ).val
  have he : b * (a - m) = a - n := by
    rw [show a - m = hu.unit.val from rfl, mul_assoc, hu.unit.inv_mul, mul_one]
  have hc : (a : K) - m ≠ 0 := by
    have hn : V.subtype (a - m) ≠ 0 :=
      fun e ↦ hu.ne_zero (V.subtype_injective (e.trans (map_zero V.subtype).symm))
    rw [map_sub, map_natCast] at hn
    exact hn
  refine ⟨b, (eq_div_iff hc).mpr ?_, (eq_div_iff h).mpr ?_⟩
  · have hh := congrArg V.subtype he
    rw [map_mul, map_sub, map_natCast, map_sub, map_natCast] at hh
    exact hh
  simpa only [map_mul, map_sub, map_natCast] using congrArg e (congrArg (residue V) he)

variable [IsGalois K A]

local notation "V" => U.comap (algebraMap K A)

/-- An algebraic target residue gives a square up to a constant after
reduction of the ratio of two source translates. -/
theorem DivisorMatch.square_ratio (p : DivisorMatch φ U d)
    [CharZero L] (F : IntermediateField ℚ L)
    (a : V) (n m : ℕ) {x : Kˣ} {y : Lˣ}
    (hx : (x : K) = ((a : K) - n) / ((a : K) - m))
    (hb : p.base.symm (residue V a) - m ≠ 0)
    (h : SquarePair φ χ x y) (b : p.W.comap (algebraMap L B)) (hy : (b : L) = y)
    (hu : IsUnit b)
    (hc : residue _ b ∈ fiberConstants F (p.W.comap (algebraMap L B))) :
    let C := fiberConstants F (p.W.comap (algebraMap L B))
    let R := ResidueField (p.W.comap (algebraMap L B))
    let t := p.base.symm (residue V a)
    ∃ c : C, c ≠ 0 ∧ ∃ z : R, z ^ 2 = algebraMap C R c / ((t - n) / (t - m)) := by
  obtain ⟨v, hv, he⟩ := reduced_ratio a p.base.symm n m hb
  obtain ⟨z, hz⟩ := p.reduce_pair h v b (hv.trans hx.symm) hy
  rw [he] at hz
  exact ⟨⟨_, hc⟩, fun e ↦ (residue_ne_zero_iff_isUnit _).mpr hu (congrArg Subtype.val e), z, hz⟩

/-- The number of distinct ratios whose partners reduce to constants
is bounded by eight times any parameter degree of the target residue. -/
theorem DivisorMatch.ratio_bound (p : DivisorMatch φ U d)
    [CharZero L] (F : IntermediateField ℚ L)
    (a : V) (hd : Transcendental (fiberConstants F (p.W.comap (algebraMap L B)))
      (p.base.symm (residue V a))) {r m : ℕ}
    (hz : ∃ z : ResidueField (p.W.comap (algebraMap L B)),
      let C := fiberConstants F (p.W.comap (algebraMap L B))
      Transcendental C z ∧ FiniteDimensional C⟮z⟯ (ResidueField (p.W.comap (algebraMap L B))) ∧
        finrank C⟮z⟯ (ResidueField (p.W.comap (algebraMap L B))) ≤ m)
    {n : Fin r → ℕ} {b : ℕ} (hn : Function.Injective n) (hb : ∀ i, n i ≠ b)
    (h : ∀ i, ∃ (x : Kˣ) (y : Lˣ), (x : K) = ((a : K) - n i) / ((a : K) - b) ∧
      SquarePair φ χ x y ∧ ∃ v : p.W.comap (algebraMap L B), (v : L) = y ∧ IsUnit v ∧
        residue _ v ∈ fiberConstants F (p.W.comap (algebraMap L B))) : r ≤ 8 * m := by
  let C := fiberConstants F (p.W.comap (algebraMap L B))
  let R := ResidueField (p.W.comap (algebraMap L B))
  have := p.char
  have : CharZero C := RingHom.charZero (algebraMap C R)
  have hn' : Function.Injective (fun i ↦ (n i : C)) := fun _ _ e ↦ hn (Nat.cast_injective e)
  have hb' (i) : (n i : C) ≠ (b : C) := (Nat.cast_injective.ne (hb i))
  have hu : p.base.symm (residue V a) - b ≠ 0 := by
    intro he
    apply hd
    rw [sub_eq_zero.mp he, ← map_natCast (algebraMap C R)]
    exact isAlgebraic_algebraMap _
  obtain ⟨z, ht, hf, hm⟩ := hz
  rw [← Fintype.card_fin r]
  refine le_trans (Gonality.quadratic_ratios ht hd hn' hb' ?_) (Nat.mul_le_mul_left 8 hm)
  intro i
  obtain ⟨x, y, hx, he, v, hv, h₁, h₂⟩ := h i
  rw [map_natCast, map_natCast]
  exact p.square_ratio F a _ _ hx hu he v hv h₁ h₂

end Nyll.NeukirchUchida.Horizontal
