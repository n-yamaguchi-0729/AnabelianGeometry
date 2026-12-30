/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Descent
public import Nyll.NeukirchUchida.Gonality.Fiber
public import Nyll.NeukirchUchida.Gonality.Product

/-! # Bounding the number of quadratic translates by gonality -/

public section

namespace Nyll.NeukirchUchida.Gonality

open AlgebraicCurve IntermediateField Module

variable {ι k F R M A : Type*} [Field k] [Field F] [Field R] [Field M] [Field A]
    [Algebra k F] [Algebra k R] [Algebra k M] [Algebra F R] [Algebra F M]
    [Algebra F A] [Algebra M A] [IsScalarTower k F R] [IsScalarTower k F M]
    [IsScalarTower F M A] [CharZero k] [CharZero A] [IsAlgClosure F A]
    [FiniteDimensional F R] [FiniteDimensional F M] [Fintype ι]

/-- Passing to a normal overfield lets us bound the degree of each product
using the given low-degree coordinate, even if the original cover is not
Galois. -/
theorem bound_in_overfield (r : Radicals k F M ι) (y : ι → R) (e : R →ₐ[F] M)
    (he : ∀ i, e (y i) = r.y i)
    (lift : ∀ g : R →ₐ[F] A, ∃ f : R →ₐ[F] M, ∀ t, algebraMap M A (f t) = g t)
    {z : R} (hz : Transcendental k z) [FiniteDimensional k⟮z⟯ R] :
    Fintype.card ι ≤ 8 * finrank k⟮z⟯ R := by
  classical
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : FiniteDimensional k⟮r.s⟯ F := by
    apply finite_of_finrank_eq_succ (n := 0)
    rw [r.gen, IntermediateField.finrank_top]
  have ht := (transcendental_algebraMap_iff (algebraMap F M).injective).mpr r.trans
  have hf : FiniteDimensional k⟮algebraMap F M r.s⟯ M := finite_coordinate
  have := isCurveOver_of_transcendental_of_perfectField ht hf
  have := essFiniteType_of_finiteDimensional_adjoin_simple hf
  have := nonempty_place_of_transcendental_of_finiteDimensional k _ ht hf
  have := finiteDimensional_lSpace_zero k M
  let I := Fiber F y (r.roots A)
  let i₀ : I := ⟨(IsScalarTower.toAlgHom F M A).comp e, fun i ↦
    congrArg (algebraMap M A) (he i)⟩
  have : Nonempty I := ⟨i₀⟩
  have hc := card_fiber (F := F) (y := y) (u := r.roots A)
    (fun i ↦ (map_ne_zero _).mpr (r.y_ne i)) (r.exists_flip A)
  by_contra! hn
  have hc' : 8 * finrank k⟮z⟯ R * Fintype.card I < finrank F R :=
    (Nat.mul_lt_mul_of_pos_right hn (Fintype.card_pos (α := I))).trans_le hc
  choose σ hσ using lift
  let f (i : I) := σ i.val
  have ha (n : ℕ) : IsAlgebraic k (∏ i : I, ((n : M) - f i z)) := by
    have hp : algebraMap M A (∏ i : I, ((n : M) - f i z)) =
        ∏ i : I, ((n : A) - i.val z) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [map_sub, map_natCast]; exact congrArg _ (hσ _ _)
    apply r.algebraic_of_small_conjugates (A := A)
    · intro g h hgh
      rw [hp]
      exact product_action n z g h hgh
    intro g
    let t (i : I) := σ (g.toAlgHom.comp i.val)
    refine ⟨∏ i, ((n : M) - t i z), ?_, small_product t i₀ hz hc' n⟩
    rw [hp, map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_sub, map_sub, map_natCast, map_natCast]
    exact congrArg ((n : A) - ·) (hσ _ _)
  have halg := algebraic_of_products (fun i : I ↦ f i z) ha i₀
  exact hz ((isAlgebraic_algHom_iff ((f i₀).restrictScalars k)
    ((f i₀).restrictScalars k).injective).mp halg)

end Nyll.NeukirchUchida.Gonality
