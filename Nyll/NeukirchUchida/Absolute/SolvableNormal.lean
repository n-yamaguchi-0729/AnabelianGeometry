/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Absolute.QuadraticCommutators
public import Nyll.NeukirchUchida.Rigid.Torsion
public import Nyll.NeukirchUchida.Cyclotomic.Detection
public import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Group

/-! # Solvable normal subgroups of absolute Galois groups -/

public section

universe u v

open Nyll.NeukirchUchida.Cyclotomic

namespace Nyll.NeukirchUchida.Absolute

variable {K : Type u} {A : Type v} [Field K] [Field A] [Algebra K A] [CharZero K]
    [Algebra.EssFiniteType ℚ K] [IsAlgClosure K A]

private theorem square_eq_one (N : Subgroup Gal(A/K)) [N.Normal] (h : ⁅N, N⁆ = ⊥)
    (g : Gal(A/K)) (hg : g ∈ N) : g ^ 2 = 1 := by
  apply eq_one_of_quadratic_commutators
  intro a
  refine ⟨{g a}, Set.finite_singleton _, ?_⟩
  intro σ ha _ hf z hz
  let c := g⁻¹ * σ⁻¹ * g * σ
  have hm : c ∈ N := by
    have ht := N.mul_mem (N.inv_mem hg) (Subgroup.Normal.conj_mem (H := N) g hg σ⁻¹)
    simpa only [c, inv_inv, mul_assoc] using ht
  have he : c * g = g * c :=
    Subgroup.mem_centralizer_iff.mp (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h hg) c hm
  have hf' : c a = a := by
    change g.symm (σ.symm (g (σ a))) = a
    rw [ha, σ.symm_apply_eq.mpr (hf _ rfl).symm, g.symm_apply_apply]
  have hc : (g ^ 2)⁻¹ * σ⁻¹ * g ^ 2 * σ = c * c := by
    calc
      _ = g⁻¹ * (c * g) * c := by
        rw [sq, mul_inv_rev]
        dsimp only [c]
        group
      _ = _ := by rw [he, inv_mul_cancel_left]
  have hs := hz c hf'
  rw [map_pow, sq_eq_sq_iff_eq_or_eq_neg] at hs
  rw [hc, AlgEquiv.mul_apply]
  rcases hs with hs | hs
  · rw [hs, hs]
  rw [hs, map_neg, hs, neg_neg]

/-- No nonidentity abelian normal subgroup exists. A quadratic
calculation first bounds the exponent by two. Commutators fix fourth
roots of unity, so none can be a nontrivial involution. -/
theorem eq_bot_of_abelian (N : Subgroup Gal(A/K)) [N.Normal] (h : ⁅N, N⁆ = ⊥) : N = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply eq_one_of_quadratic_commutators g
  intro a
  refine ⟨∅, Set.finite_empty, ?_⟩
  intro σ _ _ _ z _
  have hm : g⁻¹ * σ⁻¹ * g * σ ∈ N := by
    have ht := N.mul_mem (N.inv_mem hg) (Subgroup.Normal.conj_mem (H := N) g hg σ⁻¹)
    simpa only [inv_inv, mul_assoc] using ht
  have hfix : Fixes (g⁻¹ * σ⁻¹ * g * σ) 4 := by
    intro w hw
    change g.symm (σ.symm (g (σ w))) = w
    rw [commute_on_root g σ hw, σ.symm_apply_apply, g.symm_apply_apply]
  rw [Rigid.eq_one_of_square hfix (square_eq_one N h _ hm), AlgEquiv.one_apply]

/-- A solvable normal subgroup of the absolute Galois group is
trivial. Closedness is unnecessary. -/
theorem eq_bot_of_solvable (N : Subgroup Gal(A/K)) [N.Normal] (h : Group.IsSolvable N) :
    N = ⊥ := by
  have hn (n : ℕ) : ((Subgroup.derivedSeries N n).map N.subtype).Normal := by
    induction n with
    | zero =>
      rw [Subgroup.derivedSeries_zero, Subgroup.map_top, Subgroup.range_subtype]
      infer_instance
    | succ n ih =>
      rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator]
      infer_instance
  obtain ⟨n, he⟩ := h.solvable
  have hd : (Subgroup.derivedSeries N n).map N.subtype = ⊥ := by rw [he, Subgroup.map_bot]
  clear he
  induction n with
  | zero =>
    rwa [Subgroup.derivedSeries_zero, Subgroup.map_top, Subgroup.range_subtype] at hd
  | succ n ih =>
    have := hn n
    rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator] at hd
    exact ih (eq_bot_of_abelian _ hd)

end Nyll.NeukirchUchida.Absolute
