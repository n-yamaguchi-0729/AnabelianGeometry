/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FormalHilbert90.CocycleLifting

/-! # Untwisted character lifting on open subgroups -/

public section

namespace Nyll.NeukirchUchida.Positive

open AbFaithfulness

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {ℓ : ℕ} [Fact ℓ.Prime]

/-- Formal Hilbert 90 for the trivial action lifts any continuous
cyclic character on an open subgroup to all larger prime powers. -/
theorem lift_character (hf : FormalHilbert90 (1 : Orientation ℓ G)) (H : OpenSubgroup G)
    {s : ℕ} (hs : 1 ≤ s) (c : H → ZMod (ℓ ^ s)) (hc : Continuous c)
    (ha : ∀ g h : H, c (g * h) = c g + c h) (r : ℕ) :
    ∃ d : H → ZMod (ℓ ^ (s + r)), Continuous d ∧ (∀ g h : H, d (g * h) = d g + d h) ∧
      ∀ g, ZMod.castHom (pow_dvd_pow ℓ (Nat.le_add_right s r)) (ZMod (ℓ ^ s)) (d g) = c g := by
  let b : FiniteCocycle (1 : Orientation ℓ G) H.toSubgroup s :=
    { toFun := c
      continuous_toFun := hc
      cocycle := fun g h ↦ by
        change c (g * h) = c g + PadicInt.toZModPow s (1 : PadicInt ℓ) * c h
        rw [map_one, one_mul, ha] }
  obtain ⟨d, hd⟩ := finiteCocycle_lift_padic_of_fixed_group _ _ (hf H) s hs b
  refine ⟨fun g ↦ PadicInt.toZModPow (s + r) (d.toFun g),
    (PadicInt.continuous_toZModPow _).comp d.continuous_toFun, ?_, ?_⟩
  · intro g h
    have he : d.toFun (g * h) = d.toFun g + 1 * d.toFun h := d.cocycle g h
    simp only [he, one_mul, map_add]
  intro g
  exact (RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow s (s + r)
    (Nat.le_add_right s r)) (d.toFun g)).trans (hd g)

end Nyll.NeukirchUchida.Positive
