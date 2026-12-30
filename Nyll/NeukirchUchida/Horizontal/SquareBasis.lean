/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.SquareSystem
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Choosing normalized coordinates for a linear system -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Module

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
    {r : ℕ} {V : Submodule k F} {s : Finset (V →ₗ[k] k)} {a : F}

private theorem dual_basis {W ι : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (g : ι → Dual k W) (hg : ∀ x, (∀ i, g i x = 0) → x = 0) (hd : finrank k W = r) :
    ∃ e : Fin r → ι, ∃ b : Basis (Fin r) k W,
      ∀ i j, g (e i) (b j) = if i = j then 1 else 0 := by
  classical
  have h : Submodule.span k (Set.range g) = ⊤ := by
    rw [← Submodule.dualAnnihilator_eq_bot_iff, Submodule.eq_bot_iff]
    intro l hl
    have hx : (evalEquiv k W).symm l = 0 := by
      apply hg
      intro i
      rw [apply_evalEquiv_symm_apply]
      exact (Submodule.mem_dualAnnihilator l).mp hl (g i)
        (Submodule.subset_span (Set.mem_range_self i))
    exact (evalEquiv k W).symm.injective (hx.trans (map_zero _).symm)
  obtain ⟨t, ht, hs, hi⟩ := exists_linearIndependent k (Set.range g)
  let d : Basis t k (Dual k W) := Basis.mk hi (by
    rw [Subtype.range_coe, hs, h])
  have : Finite t := hi.finite
  let : Fintype t := Fintype.ofFinite _
  let b := d.dualBasis.map (evalEquiv k W).symm
  let e := Fintype.equivFinOfCardEq ((finrank_eq_card_basis b).symm.trans hd)
  choose f hf using fun i : t ↦ ht i.property
  refine ⟨fun i ↦ f (e.symm i), b.reindex e, fun i j ↦ ?_⟩
  rw [hf, Basis.reindex_apply, Basis.map_apply, apply_evalEquiv_symm_apply]
  have he : d (e.symm i) = (e.symm i).val := Basis.mk_apply _ _ _
  rw [← he, Basis.dualBasis_apply_self]
  simp only [e.symm.injective.eq_iff]

theorem SquareSystem.normalized (S : SquareSystem r V s a) (ha : a ≠ 0)
    (hs : ∀ x : V, (∀ l ∈ s, l x = 0) → x = 0) :
    ∃ e : Fin r → s, ∃ b : Basis (Fin r) k S.W,
      ∀ i (x y : S.W), (e i).val ⟨_, S.mul x y⟩ = b.coord i x * b.coord i y := by
  classical
  choose g hg using fun i : s ↦ S.factor i.val i.property
  have : FiniteDimensional k S.W := S.finite
  have h (x : S.W) (hx : ∀ i, g i x = 0) : x = 0 := by
    have h0 : (⟨_, S.mul x x⟩ : V) = 0 := by
      apply hs
      intro l hl
      rw [show l ⟨_, S.mul x x⟩ = _ from hg ⟨l, hl⟩ x x, hx, zero_mul]
    have he : a * x.val * x.val = 0 := congrArg Subtype.val h0
    by_contra hn
    have hn' : x.val ≠ 0 := fun hu ↦ hn (Subtype.ext hu)
    exact mul_ne_zero (mul_ne_zero ha hn') hn' he
  obtain ⟨e, b, hb⟩ := dual_basis g h S.dim
  have hc (i) : g (e i) = b.coord i := by
    apply b.ext
    intro j
    rw [hb, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  refine ⟨e, b, fun i x y ↦ ?_⟩
  rw [hg, hc]

end Nyll.NeukirchUchida.Horizontal
