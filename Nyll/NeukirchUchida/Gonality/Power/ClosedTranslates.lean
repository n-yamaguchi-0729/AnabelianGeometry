/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Power.CoverDegree
public import Nyll.NeukirchUchida.Gonality.Power.Monotonicity

/-! # Bounding power translates over algebraically closed constants -/

public section

universe u

open AlgebraicCurve IntermediateField Module

namespace Nyll.NeukirchUchida.Gonality

variable {k : Type u} {ι R : Type*} [Field k] [IsAlgClosed k] [Field R] [Algebra k R]
    [Fintype ι]

/-- A family of distinct translates with simultaneous radical lifts
over a curve is bounded by the degree of any coordinate. The curve
and both coordinates may be inseparable over their rational subfields. -/
theorem power_translates_of_isAlgClosed (n : ℕ) (hn : 1 < n) (hc : (n : k) ≠ 0)
    {z s : R} (hz : Transcendental k z) [FiniteDimensional k⟮z⟯ R]
    (hs : Transcendental k s) {a : ι → k} (ha : Function.Injective a)
    (h : ∀ i, ∃ c : k, c ≠ 0 ∧ ∃ y : R,
      y ^ n = algebraMap k R c * (s - algebraMap k R (a i))) :
    Fintype.card ι ≤ 3 * n * finrank k⟮z⟯ R := by
  choose c hc' y hy using h
  let F := k⟮s⟯
  let t : F := AdjoinSimple.gen k s
  have ht : Transcendental k t :=
    (transcendental_algebraMap_iff (algebraMap F R).injective).mp hs
  have hg : k⟮t⟯ = ⊤ := by
    apply map_injective F.val
    rw [adjoin_map, Set.image_singleton, IntermediateField.map_top, fieldRange_val]
    rfl
  have : FiniteDimensional F R := finiteDimensional_adjoin_of_transcendental z hs
  let M := adjoin F (Set.range y)
  have : IsScalarTower k M R := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k F M, ← IsScalarTower.algebraMap_apply F M R,
      ← IsScalarTower.algebraMap_apply k F R]
  let u (i : ι) : M := ⟨y i, subset_adjoin F _ (Set.mem_range_self i)⟩
  have hu (i) : u i ^ n = algebraMap F M (algebraMap k F (c i) *
      (t - algebraMap k F (a i))) := by
    apply (algebraMap M R).injective
    rw [map_pow, ← IsScalarTower.algebraMap_apply, map_mul, map_sub,
      ← IsScalarTower.algebraMap_apply k F R, ← IsScalarTower.algebraMap_apply k F R]
    exact hy i
  have htop : adjoin F (Set.range u) = ⊤ := by
    apply map_injective M.val
    rw [adjoin_map, ← Set.range_comp, IntermediateField.map_top, fieldRange_val]
    rfl
  let r : KummerFamily k F M ι n := ⟨hn, t, ht, hg, a, ha, c, hc', u, hu, htop⟩
  have : IsGalois F M := r.isGalois hc
  have : FiniteDimensional k⟮t⟯ F := by
    apply FiniteDimensional.of_finrank_pos
    rw [hg, IntermediateField.finrank_top]
    exact Nat.zero_lt_one
  have ha' := (transcendental_algebraMap_iff (algebraMap F M).injective).mpr ht
  have hf : FiniteDimensional k⟮algebraMap F M t⟯ M := finite_coordinate
  have := isCurveOver_of_transcendental_of_perfectField ha' hf
  have := essFiniteType_of_finiteDimensional_adjoin_simple hf
  obtain ⟨a₀, h₀, d₀, s₀⟩ := exists_separating_transcendental_of_perfectField ha' hf
  have := nonempty_place_of_transcendental_of_finiteDimensional k _ h₀ d₀
  have := finiteDimensional_lSpace_zero k M
  obtain ⟨x, hx, hd, hle⟩ := exists_coordinate_of_finite_extension ha' hz
  exact r.card_le_degree.trans ((r.degree_le hx).trans (Nat.mul_le_mul_left _ hle))

end Nyll.NeukirchUchida.Gonality
