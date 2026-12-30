/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCotangent

/-! # A nonzero tangent on an infinite set with finitely generated coordinates -/

public section

namespace AlgebraicCurve.Constructible

variable {K A X : Type*} [Field K] [CommRing A] [Algebra K A]

/-- A zero cotangent space isolates a character by a single function. -/
private theorem exists_separator_of_zero_cotangent [IsNoetherianRing A]
    (e : X → A →ₐ[K] K) (h : ∀ i j, i ≠ j → ∃ a, e i a ≠ e j a)
    (i : X) (hi : Subsingleton (RingHom.ker (e i).toRingHom).Cotangent) :
    ∃ f : A, e i f = 1 ∧ ∀ j, i ≠ j → e j f = 0 := by
  let I := RingHom.ker (e i).toRingHom
  have hid : IsIdempotentElem I := I.cotangent_subsingleton_iff.mp hi
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
    I I (IsNoetherian.noetherian I) (by rw [smul_eq_mul]; exact hid.ge)
  refine ⟨1 - r, ?_, fun j hij => ?_⟩
  · rw [map_sub, map_one, show e i r = 0 from hr, sub_zero]
  · obtain ⟨a, ha⟩ := h i j hij
    let b := a - algebraMap K A (e i a)
    have hb : b ∈ I := by
      change e i (a - algebraMap K A (e i a)) = 0
      rw [map_sub, (e i).commutes, Algebra.algebraMap_self_apply, sub_self]
    have hb' : e j b ≠ 0 := by
      unfold b
      rw [map_sub, (e j).commutes, Algebra.algebraMap_self_apply]
      exact sub_ne_zero.mpr ha.symm
    have hz : (1 - r) * b = 0 := by
      rw [sub_mul, one_mul, show r * b = b from hr' b hb, sub_self]
    exact (mul_eq_zero.mp (show e j (1 - r) * e j b = 0 by
      rw [← map_mul, hz, map_zero])).resolve_right hb'

/-- A noetherian ring cannot supply a separate characteristic function
for every member of an infinite family of rational points. -/
theorem exists_nontrivial_cotangent [IsNoetherianRing A] [Infinite X]
    (e : X → A →ₐ[K] K) (h : ∀ i j, i ≠ j → ∃ a, e i a ≠ e j a) :
    ∃ i, Nontrivial (RingHom.ker (e i).toRingHom).Cotangent := by
  classical
  by_contra hn
  have hz (i : X) : Subsingleton (RingHom.ker (e i).toRingHom).Cotangent :=
    not_nontrivial_iff_subsingleton.mp fun hi => hn ⟨i, hi⟩
  choose f hf hf' using fun i => exists_separator_of_zero_cotangent e h i (hz i)
  have hi : Function.Injective f := by
    intro i j hij
    by_contra he
    have h₀ := hf' i j he
    rw [hij, hf] at h₀
    exact one_ne_zero h₀
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := A) (Set.range f)).mp (IsNoetherian.noetherian _)
  obtain ⟨i, hu⟩ := (s.finite_toSet.preimage hi.injOn).exists_notMem
  have hle : Submodule.span A (Set.range f) ≤ RingHom.ker (e i).toRingHom := by
    rw [he, Submodule.span_le]
    intro a ha
    obtain ⟨j, rfl⟩ := hs ha
    exact hf' j i (by intro hji; subst j; exact hu ha)
  have h₀ : e i (f i) = 0 := hle (Submodule.subset_span (Set.mem_range_self i))
  exact one_ne_zero ((hf i).symm.trans h₀)

/-- On an infinite set, any finitely generated coordinate algebra separating
the points admits a nonzero first-order variation at one of them. -/
theorem exists_nonzero_tangent [Infinite X] (S : Subalgebra K (X → K))
    [Algebra.FiniteType K S] (h : ∀ i j : X, i ≠ j → ∃ a : S, a.val i ≠ a.val j) :
    ∃ i : X, ∃ δ : S →ₗ[K] K, δ ≠ 0 ∧
      ∀ a b : S, δ (a * b) = a.val i * δ b + b.val i * δ a := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K S
  let e : X → S →ₐ[K] K := fun i => (Pi.evalAlgHom K (fun _ : X => K) i).comp S.val
  obtain ⟨i, hi⟩ := exists_nontrivial_cotangent e h
  exact ⟨i, exists_tangent_of_nontrivial_cotangent (e i) hi⟩

end AlgebraicCurve.Constructible
