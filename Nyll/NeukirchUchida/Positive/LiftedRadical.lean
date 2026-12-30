/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.InvariantRoot
public import Nyll.NeukirchUchida.Positive.CharacterLift

/-! # Lifting a radical and comparing its conjugate -/

public section

namespace Nyll.NeukirchUchida.Positive

open KummerTheory AbFaithfulness Nyll.NeukirchUchida.Cyclotomic

variable {K S : Type*} [Field K] [Field S] [Algebra K S] [IsGalois K S]
    {ℓ s r a : ℕ} [hp : Fact ℓ.Prime] {H : OpenSubgroup Gal(S/K)}
    {E : IntermediateField K S} {σ : Gal(S/K)}

/-- A lift of a character to a larger modulus gives a Kummer witness
over the geometric subgroup. Its reduction differs from the original
radical by an element of the geometric field. -/
theorem lifted_radical (hf : FormalHilbert90 (1 : Orientation ℓ Gal(S/K)))
    (hs : 1 ≤ s) (hi : ∀ g : Gal(S/E), g.restrictScalars K ∈ H)
    (hH : ∀ g ∈ H, Fixes g (ℓ ^ s)) (hE : ∀ g : Gal(S/E), Fixes g (ℓ ^ (s + r)))
    (hσ : σ ∈ H) (e : Gal(E/K)) (h : ∀ x : E, (e x : S) = σ x)
    (ha : ∀ y : S, y ^ ℓ ^ (s + r) = 1 → σ y = y ^ a)
    {u : S} (hu : u ≠ 0) (hu' : ∀ g ∈ H, g (u ^ ℓ ^ s) = u ^ ℓ ^ s)
    {ζ : Sˣ} (hζ : IsPrimitiveRoot ζ (ℓ ^ (s + r))) :
    ∃ z : S, z ≠ 0 ∧ ∀ g : Gal(S/E),
      g (z ^ ℓ ^ (s + r)) = z ^ ℓ ^ (s + r) ∧
      g (z ^ ℓ ^ r / u) = z ^ ℓ ^ r / u ∧ g (σ z / z ^ a) = σ z / z ^ a := by
  have hmul : ℓ ^ (s + r) = ℓ ^ s * ℓ ^ r := pow_add ℓ s r
  have hζ' := hζ.pow (pow_pos hp.out.pos _) (hmul.trans (Nat.mul_comm _ _))
  obtain ⟨c, hc, hc', hu''⟩ := root_character H hζ' hH hu hu'
  obtain ⟨d, hd, hd', hc₁⟩ := lift_character hf H hs c hc hc' r
  let i (g : Gal(S/E)) : H := ⟨g.restrictScalars K, hi g⟩
  have hdc : Continuous (d ∘ i) := hd.comp
    ((InfiniteGalois.restrictScalarsHom_continuous K E S).subtype_mk hi)
  obtain ⟨z, hz, he⟩ := eigenvector hζ hE _ hdc (fun g j ↦ hd' (i g) (i j))
  refine ⟨z, hz, fun g ↦ ⟨?_, ?_, fixed_quotient_of_character hζ hd' hi he hσ e h ha g⟩⟩
  · rw [map_pow, he, mul_pow, ← Units.val_pow_eq_pow_val,
      primitiveRootCoordinate_pow_eq_one, Units.val_one, one_mul]
  have hre : (primitiveRootCoordinate hζ ((d ∘ i) g) : S) ^ ℓ ^ r =
      (primitiveRootCoordinate hζ' (c (i g)) : S) := by
    rw [← Units.val_pow_eq_pow_val, primitiveRootCoordinate_reduction _ _ _ hmul,
      Function.comp_apply, hc₁]
  have hg : g u = (primitiveRootCoordinate hζ' (c (i g)) : S) * u := hu'' (i g)
  rw [map_div₀, map_pow, he, mul_pow, hre, hg, mul_div_mul_left _ _ (Units.ne_zero _)]

end Nyll.NeukirchUchida.Positive
