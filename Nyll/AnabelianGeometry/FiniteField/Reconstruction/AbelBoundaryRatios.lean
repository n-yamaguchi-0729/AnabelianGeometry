/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSemilocalField
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusSlices

/-! # Boundary ratios after matching the marked places -/

public section

universe u

namespace AlgebraicCurve.Modulus

variable {K F G : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Field G] [Algebra K G] [IsCurveOver K G] {r : ℕ}
  {A : Type*} [CommGroup A] {q p : (Fin r → Kˣ) →* A}
  {S : Finset (Place K F)} {T : Finset (Place K G)}
  {e : Place K F ≃ Place K G} {α : Fin r ≃ ↥S} {β : Fin r ≃ ↥T}

/-- A possibly new boundary permutation affects neither the orders of
semilocal units nor their induced comparison on the boundary group. -/
theorem BoundaryTransport.ratios
    (ht : BoundaryTransport e (fun i => (α i).val) (fun i => (β i).val) q p)
    (hs : ∀ v, e v ∈ T ↔ v ∈ S) (τ : Equiv.Perm (Fin r)) (ρ : K ≃* K)
    (hρ : ∀ z y, q z = p y → ∀ i j, ρ ((z i : K) / (z j : K)) =
      (y (τ i) : K) / (y (τ j) : K))
    (e' : Place K F ≃ Place K G) (ho : ∀ v, v ∉ S → e' v = e v)
    (hb : ∀ i, e' (α i).val = (β (τ i)).val) :
    BoundaryRatios e' (↑S) (↑T) ρ := by
  intro f g hfg P hP Q hQ a b c d ha hb' hc hd
  have h (v) : (e v).ord (g.val : G) = v.ord (f.val : F) := by
    by_cases hv : v ∈ S
    · exact (g.property (e v) ((hs v).mpr hv)).trans (f.property v hv).symm
    rw [← ho v hv, hfg]
  obtain ⟨z, hz⟩ := exists_boundary_units (P := fun i => (α i).val) f.val.ne_zero
    (fun i => f.property _ (α i).property)
  obtain ⟨y, hy⟩ := exists_boundary_units (P := fun i => (β i).val) g.val.ne_zero
    (fun i => g.property _ (β i).property)
  have he := ht _ _ z y f.val.ne_zero g.val.ne_zero h hz hy
  obtain ⟨i, hi⟩ := α.surjective ⟨P, hP⟩
  obtain ⟨j, hj⟩ := α.surjective ⟨Q, hQ⟩
  have h₁ : (α i).val.HasValue (f.val : F) (z i : K) := hz i
  have h₂ : (α j).val.HasValue (f.val : F) (z j : K) := hz j
  have h₃ : (β (τ i)).val.HasValue (g.val : G) (y (τ i) : K) := hy (τ i)
  have h₄ : (β (τ j)).val.HasValue (g.val : G) (y (τ j) : K) := hy (τ j)
  rw [hi] at h₁
  rw [hj] at h₂
  rw [← hb, hi] at h₃
  rw [← hb, hj] at h₄
  rw [← h₁.unique ha, ← h₂.unique hb', ← h₃.unique hc, ← h₄.unique hd]
  exact hρ z y he i j

end AlgebraicCurve.Modulus
