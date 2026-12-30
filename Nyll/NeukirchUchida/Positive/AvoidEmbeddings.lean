/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Reduced
public import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Separating finitely many field embeddings by one translated power -/

public section

namespace Nyll.NeukirchUchida.Positive

open scoped Pointwise

variable {K A : Type*} [Field K] [Field A] [Infinite K]

/-- The equalizer of two distinct embeddings of an infinite field has
infinite additive index. The two differences at `x` and `c * x` already
determine `x` whenever the embeddings disagree at `c`. -/
theorem infiniteIndex_equalizer {f g : K →+* A} (h : f ≠ g) :
    ¬ (f.toAddMonoidHom - g.toAddMonoidHom).ker.FiniteIndex := by
  obtain ⟨c, hc⟩ := DFunLike.ne_iff.mp h
  let d := f.toAddMonoidHom - g.toAddMonoidHom
  intro hf
  have : Finite (K ⧸ d.ker) := AddSubgroup.finite_quotient_of_finiteIndex
  have : Finite d.range :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange d).toEquiv
  let j (x : K) := (d.rangeRestrict x, d.rangeRestrict (c * x))
  suffices hj : Function.Injective j by
    have : Finite K := Finite.of_injective j hj
    exact not_finite K
  intro x y he
  have h₁ : d x = d y := congrArg (fun z : d.range × d.range ↦ z.1.val) he
  have h₂ : d (c * x) = d (c * y) := congrArg (fun z : d.range × d.range ↦ z.2.val) he
  have ha : f (x - y) = g (x - y) :=
    sub_eq_zero.mp (show d (x - y) = 0 by rw [map_sub, h₁, sub_self])
  have hb : f (c * (x - y)) = g (c * (x - y)) :=
    sub_eq_zero.mp (show d (c * (x - y)) = 0 by rw [mul_sub, map_sub, h₂, sub_self])
  rw [map_mul, map_mul, ha] at hb
  by_contra hn
  exact hc (mul_right_cancel₀ ((map_ne_zero g).mpr (sub_ne_zero.mpr hn)) hb)

/-- A prescribed translational offset for every embedding can be imposed
without losing the primitive-element property. -/
theorem exists_separating_translate {ι : Type*} [Finite ι]
    (f : ι → K →+* A) (hf : Function.Injective f) (a : ι → A) :
    ∃ t : K, Function.Injective fun i ↦ a i + f i t := by
  classical
  let J := {z : ι × ι // z.1 ≠ z.2 ∧ ∃ x : K, a z.1 + f z.1 x = a z.2 + f z.2 x}
  let _ := Fintype.ofFinite J
  choose b hb using fun j : J ↦ j.property.2
  let H (j : J) := ((f j.val.1).toAddMonoidHom - (f j.val.2).toAddMonoidHom).ker
  by_contra h
  have hc : ⋃ j ∈ Finset.univ, b j +ᵥ (H j : Set K) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    have hn : ¬Function.Injective (fun i ↦ a i + f i t) := fun he ↦ h ⟨t, he⟩
    obtain ⟨i, k, he, hik⟩ := Function.not_injective_iff.mp hn
    let j : J := ⟨(i, k), hik, t, he⟩
    have he' : a i + f i (b j) = a k + f k (b j) := hb j
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ _, t - b j, ?_,
      show b j + (t - b j) = t by rw [add_comm, sub_add_cancel]⟩
    change f i (t - b j) - f k (t - b j) = 0
    rw [map_sub, map_sub, sub_eq_zero]
    have hsub := congrArg₂ (fun x y : A ↦ x - y) he he'
    simpa only [add_sub_add_left_eq_sub] using hsub
  obtain ⟨j, _, hj⟩ := AddSubgroup.exists_finiteIndex_of_leftCoset_cover hc
  exact infiniteIndex_equalizer (hf.ne j.property.1) hj

/-- One characteristic-power change of a given element separates all the
embeddings in a finite collection. -/
theorem exists_separating_pow_shift (p : ℕ) [Fact p.Prime] [CharP K p] [CharP A p]
    {ι : Type*} [Finite ι] (f : ι → K →+* A) (hf : Function.Injective f) (x : K) :
    ∃ t : K, Function.Injective fun i ↦ f i (x + t ^ p) := by
  let g (i) := (f i).comp (frobenius K p)
  have hg : Function.Injective g := by
    intro i j hij
    apply hf
    ext y
    apply frobenius_inj A p
    change f i y ^ p = f j y ^ p
    rw [← map_pow, ← map_pow]
    exact DFunLike.congr_fun hij y
  obtain ⟨t, ht⟩ := exists_separating_translate g hg (fun i ↦ f i x)
  refine ⟨t, fun i j he ↦ ht ?_⟩
  change f i (x + t ^ p) = f j (x + t ^ p) at he
  rw [map_add, map_add] at he
  exact he

end Nyll.NeukirchUchida.Positive
