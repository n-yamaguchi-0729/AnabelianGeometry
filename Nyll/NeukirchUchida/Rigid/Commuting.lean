/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Sign
public import Nyll.NeukirchUchida.Rigid.Criterion
import Mathlib.Tactic.Ring

/-!
# Commuting Galois elements give a common valuation

If one commuting element moves a square root of x and the other fixes it,
the latter fixes a square root of `1-x`. The proof factors `1-x` in the
quadratic extension and takes a further square root. Over the field of
two elements this implies the rigid sum criterion directly.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Rigid

variable {K A V : Type*} [Field K] [Field A] [Algebra K A] [AddCommGroup V]

/-- The normalized sum criterion suffices for all sums. -/
theorem IsLog.rigidSum {f : K → V} (h : IsLog f)
    (hd : ∀ x, f x ≠ 0 → f (1 - x) = 0 ∨ f (1 - x) = f x) : RigidSum f := by
  intro x y hx hy hne
  let t := -(x⁻¹ * y)
  have ht : f t = -f x + f y := by
    unfold t
    rw [h.neg, h.mul (inv_ne_zero hx) hy, h.inv]
  have hn : f t ≠ 0 := by rw [ht, ne_eq, neg_add_eq_zero]; exact hne
  have hn' : 1 - t ≠ 0 := sub_ne_zero.mpr (fun he ↦ hn (he ▸ h.one))
  have he : x + y = x * (1 - t) := by
    simp only [t, sub_neg_eq_add, mul_add, mul_one, mul_inv_cancel_left₀ hx]
  rw [he, h.mul hx hn']
  rcases hd t hn with e | e
  · exact Or.inl (by rw [e, add_zero])
  · exact Or.inr (by rw [e, ht, add_neg_cancel_left])

variable {σ τ : Gal(A/K)}

/-- Commutation on all the iterated square roots needed for the Steinberg relation. -/
def CommuteRadicals (σ τ : Gal(A/K)) : Prop :=
  ∀ (w : A) (x : K), (w ^ 2 - 1) ^ 2 = algebraMap K A x → σ (τ w) = τ (σ w)

theorem CommuteRadicals.symm (h : CommuteRadicals σ τ) : CommuteRadicals τ σ :=
  fun w x hx ↦ (h w x hx).symm

theorem CommuteRadicals.mul (h : CommuteRadicals σ τ) : CommuteRadicals σ (σ * τ) := by
  intro w x he
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h w x he]

variable [CharZero K] [IsAlgClosure K A]

omit [CharZero K] in
/-- The Steinberg relation for signs of commuting automorphisms. -/
theorem complementary_fixed (h : CommuteRadicals σ τ) {x : K}
    (hs : squareCharacter σ x ≠ 0) (ht : squareCharacter τ x = 0) :
    squareCharacter τ (1 - x) = 0 := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K A x) (by decide : 0 < 2)
  have hs' : σ u = -u := by
    have e : σ u ^ 2 = u ^ 2 := by rw [← map_pow, hu, σ.commutes]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left (mt (squareCharacter_zero_iff σ hu).mpr hs)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (1 + u) (by decide : 0 < 2)
  have ht' : τ w ^ 2 = w ^ 2 := by
    rw [← map_pow, hw, map_add, map_one, (squareCharacter_zero_iff τ hu).mp ht]
  have hs'' : (w * σ w) ^ 2 = algebraMap K A (1 - x) := by
    rw [mul_pow, ← map_pow, hw, map_add, map_one, hs', map_sub, map_one, ← hu]
    ring
  apply (squareCharacter_zero_iff τ hs'').mpr
  have e := h.symm w x (by rw [hw, add_sub_cancel_left, hu])
  rw [map_mul, e]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht' with e' | e' <;> simp only [e', map_neg, mul_neg,
    neg_mul, neg_neg]

private theorem two_coordinates :
    ∀ a b c d : ZMod 2, (a ≠ 0 → b = 0 → d = 0) →
      (b ≠ 0 → a = 0 → c = 0) → (a ≠ 0 → a + b = 0 → c + d = 0) →
      (a, b) ≠ (0, 0) → (c, d) = (0, 0) ∨ (c, d) = (a, b) := by
  decide

/-- The signs of two commuting elements satisfy the normalized rigid sum
test at every element of the base field. -/
theorem complementary_pair (h : CommuteRadicals σ τ) (x : K)
    (hx : (squareCharacter σ x, squareCharacter τ x) ≠ (0, 0)) :
    (squareCharacter σ (1 - x), squareCharacter τ (1 - x)) = (0, 0) ∨
      (squareCharacter σ (1 - x), squareCharacter τ (1 - x)) =
        (squareCharacter σ x, squareCharacter τ x) := by
  refine two_coordinates _ _ _ _ (complementary_fixed h) (complementary_fixed h.symm) ?_ hx
  intro hs ht
  rw [← squareCharacter_product] at ht ⊢
  exact complementary_fixed h.mul hs ht

/-- Two independent sign characters commuting on the indicated radicals and fixing
a square root of minus one determine a nontrivial common valuation.
Both kill the principal units, and their combined image on units has order at most two. -/
theorem CommuteRadicals.valuation (h : CommuteRadicals σ τ)
    (hs : ∀ z : A, z ^ 2 = -1 → σ z = z) (ht : ∀ z : A, z ^ 2 = -1 → τ z = z)
    {x y : K} (hx : squareCharacter σ x ≠ 0) (hx' : squareCharacter τ x = 0)
    (hy : squareCharacter τ y ≠ 0) :
    ∃ (O : ValuationSubring K) (t : ZMod 2 × ZMod 2), O ≠ ⊤ ∧
      (∀ u ∈ O.unitGroup, (squareCharacter σ (u : K), squareCharacter τ (u : K)) = 0 ∨
        (squareCharacter σ (u : K), squareCharacter τ (u : K)) = t) ∧
      (∀ u ∈ O.principalUnitGroup, squareCharacter σ (u : K) = 0 ∧
        squareCharacter τ (u : K) = 0) := by
  let f (a : K) := (squareCharacter σ a, squareCharacter τ a)
  have h₁ := squareCharacter_isLog σ hs
  have h₂ := squareCharacter_isLog τ ht
  have hf : IsLog f :=
    ⟨Prod.ext h₁.zero h₂.zero, fun a ↦ Prod.ext (h₁.neg a) (h₂.neg a),
      fun ha hb ↦ Prod.ext (h₁.mul ha hb) (h₂.mul ha hb)⟩
  have hr : RigidSum f := hf.rigidSum (complementary_pair h)
  have hfx : f x ≠ 0 := fun e ↦ hx (congrArg Prod.fst e)
  have hfy : f y ≠ 0 := fun e ↦ hy (congrArg Prod.snd e)
  have hne : f x ≠ f y := fun e ↦ hy ((congrArg Prod.snd e).symm.trans hx')
  obtain ⟨O, t, hn, -, hu, hp⟩ := hr.nontrivial_valuation hf hfx hfy hne
  exact ⟨O, t, hn, hu, fun u hm ↦ ⟨congrArg Prod.fst (hp u hm), congrArg Prod.snd (hp u hm)⟩⟩

omit [CharZero K] [IsAlgClosure K A] in
/-- Commuting automorphisms are a special case, as are certain nonabelian pairs. -/
theorem commuteRadicals_of_commute (h : Commute σ τ) : CommuteRadicals σ τ :=
  fun w _ _ ↦ DFunLike.congr_fun h.eq w

end Nyll.NeukirchUchida.Rigid
