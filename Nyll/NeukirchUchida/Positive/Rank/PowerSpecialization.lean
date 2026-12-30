/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.MatchSymmetry
public import Nyll.NeukirchUchida.Positive.Rank.GeometricRatioBound
public import Nyll.NeukirchUchida.Positive.Rank.TranslateFamily

/-! # Geometric powers force algebraic specialization -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing IntermediateField Module
open scoped Horizontal
open Horizontal (fiberConstants)

variable {ι K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {p d m : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) A]
    {U : ι → ValuationSubring A} {l : Filter ι} (F : ι → IntermediateField (ZMod p) K)

local notation "C" => constantExtension (ZMod p) K A
local notation "V" i:max => (ValuationSubring.comap (U i) (algebraMap K A))
local notation "baseK" i:max => fiberConstants (F i) (V i)

/-- A uniform bound on the relative gonality of the reductions
excludes simultaneous power reductions of all translates of a
nonconstant parameter. The relative coefficient field may vary. -/
theorem specializes_of_powers (hv : ∀ i, IsDivisorial (ZMod p) (V i))
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 1))
    (hg : ∀ᶠ i in l, ∃ z : ResidueField (V i), Transcendental (baseK i) z ∧
      FiniteDimensional (baseK i)⟮z⟯ (ResidueField (V i)) ∧
      finrank (baseK i)⟮z⟯ (ResidueField (V i)) ≤ m)
    {ℓ : ℕ} (hℓ : 1 < ℓ) (hn : p.Coprime ℓ)
    (hp : ∀ x : (C)ˣ, ∀ᶠ i in l, ∀ hx : algebraMap C A x ∈ U i, IsUnit (⟨_, hx⟩ : U i) →
      ∃ z ∈ perfectClosure (ResidueField ((U i).comap (algebraMap C A))) (ResidueField (U i)),
        z ^ ℓ = residue (U i) ⟨_, hx⟩)
    (t : K) (ht : ∀ᶠ i in l, algebraMap K A t ∈ U i) :
    ∀ᶠ i in l, (DivisorMatch.refl (hv i) hd).specializes (F i) t := by
  obtain ⟨c, x, hx⟩ := nonzero_translates (p := p) (A := A) t
  let r := 3 * ℓ * m + 1
  have hi := eventually_all.mpr fun j : Fin r ↦ hp (x (j.val + 1) / x 0)
  let a (j : Fin r) := c (j.val + 1)
  have hinj : Function.Injective a := fun _ _ e ↦ Fin.ext (Nat.succ.inj (c.injective e))
  have hne (j : Fin r) : a j ≠ c 0 := c.injective.ne (Nat.succ_ne_zero _)
  filter_upwards [hi, ht, hg] with i hxi hti hgi
  by_contra hs
  apply Nat.not_succ_le_self (3 * ℓ * m)
  rw [← Fintype.card_fin (Nat.succ (3 * ℓ * m))]
  refine (DivisorMatch.refl (hv i) hd).geometric_ratio_bound (F i) hti hs hgi hℓ hn hinj hne ?_
  intro j
  have he : algebraMap C A (↑(x (j.val + 1) / x 0) : C) =
      (algebraMap K A t - (a j : A)) / (algebraMap K A t - (c 0 : A)) := by
    rw [Units.val_div_eq_div_val, map_div₀, hx, hx]
  dsimp only
  rw [← he]
  intro h hu
  obtain ⟨z, hz, hz'⟩ := hxi j h hu
  let _ := fibreAlgebra (F i) (U i)
  exact ⟨1, isAlgebraic_one, one_ne_zero, z, hz, hz'.trans (div_one _).symm⟩

end Nyll.NeukirchUchida.Positive
