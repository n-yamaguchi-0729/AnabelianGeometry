/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusFormsPair
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusPermutation
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusScalars
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusSystem

/-! # Scalar transport on a boundary with at least three points -/

public section

universe u

namespace AlgebraicCurve.Modulus

open Divisor

variable {K : Type u} [Field K] [IsAlgClosed K] {r : ℕ}
  {A : Type*} [CommGroup A] {q p : (Fin r → Kˣ) →* A}
  (hq : ∀ z, q z = 1 ↔ ∃ c : Kˣ, ∀ i, z i = c)
  (hp : ∀ z, p z = 1 ↔ ∃ c : Kˣ, ∀ i, z i = c)

include hq hp

private theorem axis_in_union (hr : 2 ≤ r) (hs : Function.Surjective p)
    {l m : (Fin r → K) →ₗ[K] K} (he : torusSlice q l = torusSlice p m)
    (hl : ∀ i, l (Pi.single i 1) ≠ 0) (hm : ∀ i, m (Pi.single i 1) ≠ 0)
    (i : Fin r) (a : Kˣ) : ∃ j, torusAxis q i a ∈ (torusAxis p j).range := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  rcases eq_or_ne a 1 with rfl | ha
  · exact ⟨i, by rw [map_one]; exact (torusAxis p i).range.one_mem⟩
  apply exists_torusAxis_of_disjoint p hp hs m hm
  rw [← he]
  exact fun _ hx => torusAxis_mul_notMem q hq l i (hl i) ha hx

variable {F G : Type u} [Field F] [Algebra K F] [IsCurveOver K F]
  [Algebra.EssFiniteType K F] [Field G] [Algebra K G] [IsCurveOver K G]
  {P : Fin r → Place K F} {Q : Fin r → Place K G} {e : Place K F ≃ Place K G}

/-- In genus one each axis is fixed by a distinguished linear system.
In genus zero the open hyperplane determines all the axes as a set. -/
theorem BoundaryTransport.exists_scalar (ht : BoundaryTransport e P Q q p)
    (hpr : ∀ B : Divisor K F, IsPrincipal (Finsupp.domCongr e B) ↔ B.IsPrincipal)
    (hQ : ∀ i, Q i = e (P i)) (hr : 3 ≤ r) (hi : Function.Injective P)
    (hg : genusFF K F ≤ 1) (hs : Function.Surjective q) (hs' : Function.Surjective p) :
    ∃ (τ : Equiv.Perm (Fin r)) (ρ : K ≃* K), (genusFF K F = 1 → τ = Equiv.refl _) ∧
      ∀ z y, q z = p y → ∀ i j, ρ ((z i : K) / (z j : K)) = (y (τ i) : K) / (y (τ j) : K) := by
  have hr' : 2 ≤ r := by omega
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr'
  have hf (i : Fin r) : ∃ l m, torusSlice q l = torusSlice p m ∧ l 1 = 0 ∧ m 1 = 0 ∧
      (∀ j, l (Pi.single j 1) = 0 ↔ genusFF K F = 1 ∧ j = i) ∧
      ∀ j, m (Pi.single j 1) = 0 ↔ genusFF K F = 1 ∧ j = i := by
    obtain ⟨D, hd, ha, he, hz, hc⟩ := exists_low_genus_boundary_system hg hr hi i
    obtain ⟨l, m, hlm, hl, hm, ht₁, ht₂⟩ := ht.exists_forms hpr hQ hr' hi hd ha he hz
    exact ⟨l, m, hlm, hl, hm, fun j => (ht₁ j).trans (hc j), fun j => (ht₂ j).trans (hc j)⟩
  by_cases h₁ : genusFF K F = 1
  · have he (i) : (torusAxis q i).range = (torusAxis p i).range := by
      obtain ⟨l, m, hlm, hl, hm, hl', hm'⟩ := hf i
      ext t
      rw [mem_torusAxis_iff_preserves q hq hs l hl i ((hl' i).mpr ⟨h₁, rfl⟩)
          (fun j hji h => hji ((hl' j).mp h).2),
        mem_torusAxis_iff_preserves p hp hs' m hm i ((hm' i).mpr ⟨h₁, rfl⟩)
          (fun j hji h => hji ((hm' j).mp h).2), hlm]
    obtain ⟨ρ, hρ⟩ := exists_scalar_of_torus_axes q p hq hp (Equiv.refl _) he
    exact ⟨Equiv.refl _, ρ, fun _ => rfl, hρ⟩
  obtain ⟨l, m, hlm, -, -, hl, hm⟩ := hf ⟨0, by omega⟩
  have hl' (j) : l (Pi.single j 1) ≠ 0 := fun h => h₁ ((hl j).mp h).1
  have hm' (j) : m (Pi.single j 1) ≠ 0 := fun h => h₁ ((hm j).mp h).1
  have hcard : 3 ≤ Fintype.card (Fin r) := by rw [Fintype.card_fin]; exact hr
  obtain ⟨τ, hτ⟩ := exists_torus_permutation q p hq hp hcard hcard
    (axis_in_union hq hp hr' hs' hlm hl' hm') (axis_in_union hp hq hr' hs hlm.symm hm' hl')
  obtain ⟨ρ, hρ⟩ := exists_scalar_of_torus_axes q p hq hp τ hτ
  exact ⟨τ, ρ, fun h => (h₁ h).elim, hρ⟩

end AlgebraicCurve.Modulus
