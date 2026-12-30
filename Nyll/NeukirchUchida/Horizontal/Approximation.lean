/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Matched
public import Nyll.NeukirchUchida.KummerMap.Divisibility

/-!
# Separate approximations suffice for aligned constants

The maps on roots of unity commute with all divisibility transitions.
One may therefore find a representative separately at each exponent, under
a common dimension bound and place-by-place height bounds.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing IntermediateField KummerMap

variable {Ω K L A B : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    {i : Ω →+* A} {j : Ω →+* B}

/-- The comparisons induced by two copies of the constants commute with
restriction to a smaller group of roots of unity. -/
theorem cut_compareRoots {m n : ℕ} [NeZero m] [NeZero n] (d : m ∣ n) :
    cut d (compareRoots i j n) = compareRoots i j m := by
  apply MulEquiv.ext
  intro ζ
  obtain ⟨x, rfl⟩ := (constantRoots j m).surjective ζ
  have he : incl d (constantRoots j m x) = constantRoots j n (incl d x) :=
    rootsOfUnity.coe_injective rfl
  apply rootsOfUnity.coe_injective
  change (compareRoots i j n (incl d (constantRoots j m x))).val.val = _
  rw [he, compareRoots, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, compareRoots,
    MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

variable [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} (h : Aligned φ i j)
    (𝓕 : Filter (Matched φ)) (H : OpenSubgroup Gal(A/K))

local notation "D" => imageFixedField φ H
local notation "F" => fixedField H.toSubgroup

/-- Approximation at each separate exponent. Only the ambient rational
span and the bound at each good place are fixed as the exponent varies. -/
def Approximate (x : Dˣ) : Prop :=
  ∃ s : Set (F)ˣ, (Submodule.span ℚ (Units.val '' s)).FG ∧
    (∀ᶠ P in 𝓕, ∃ B : ℝ, ∀ a : P.U.comap (algebraMap F A),
      (a : F) ∈ Units.val '' s →
      Height.mulHeight₁ (residue _ a) ≤ B) ∧
    ∀ n : ℕ, [NeZero n] → ∃ y ∈ s,
      (h.equivariant H n).equiv (classOf n x) = classOf n y

/-- Take one exponent divisible by all members of the finite test set.
The corresponding single Kummer class suffices for the entire set. -/
theorem Approximate.bounded {x : Dˣ} (ha : Approximate h 𝓕 H x) :
    BoundedLift 𝓕 (fun P ↦ P.U.comap (algebraMap F A))
      (fun n hn ↦ kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x) := by
  obtain ⟨s, hs, hb, hex⟩ := ha
  refine ⟨s, hs, hb, fun t ↦ ?_⟩
  let N := (t.sup id).factorial
  have : NeZero N := ⟨(Nat.factorial_pos _).ne'⟩
  obtain ⟨y, hy, he⟩ := hex N
  refine ⟨y, hy, fun n hn hn₀ ↦ ?_⟩
  have : NeZero n := ⟨hn₀⟩
  have d : n ∣ N := Nat.dvd_factorial (Nat.pos_of_ne_zero hn₀) (Finset.le_sup (f := id) hn)
  have hp := (((h.equivariant H N).equiv_apply_iff x y).mp he).cut d
  rw [cut_compareRoots] at hp
  exact ((h.equivariant H n).equiv_apply_iff x y).mpr hp

end Nyll.NeukirchUchida.Horizontal
