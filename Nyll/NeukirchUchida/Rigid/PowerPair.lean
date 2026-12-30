/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.GroupTest
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# A nontrivial 2-adic power relation under continuous homomorphisms
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Rigid

open Nyll.NeukirchUchida.Cyclotomic

variable {G T : Type*} [Group G] [Group T] [TopologicalSpace G] [TopologicalSpace T]
    {σ τ : G}

/-- The power relation of two pro-2 elements. The conjugation exponent agrees
with one modulo four, but not modulo all powers of two. The target is allowed
to be trivial, so the definition passes to arbitrary continuous images. -/
structure PowerPair (σ τ : G) : Prop where
  /-- The conjugator has pro-2 order. -/
  left : IsPElement 2 σ
  /-- The conjugated element has pro-2 order. -/
  right : IsPElement 2 τ
  /-- Congruence on the first two layers. -/
  power : PowerCongruence σ τ 1 4
  /-- A nonidentity exponent at a finite layer. -/
  nontrivial : ∃ a m : ℕ, PowerCongruence σ τ a (2 ^ m) ∧ ¬a ≡ 1 [MOD 2 ^ m]

private theorem map_power (f : G →ₜ* T) {a m : ℕ} (h : PowerCongruence σ τ a m) :
    PowerCongruence (f σ) (f τ) a m := by
  unfold PowerCongruence at *
  rw [← map_inv, ← map_mul, ← map_mul]
  refine map_mem_closure f.continuous h ?_
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, hi, (map_pow f τ i).symm⟩

private theorem map_pro (f : G →ₜ* T) (h : IsPElement 2 σ) : IsPElement 2 (f σ) := by
  intro U
  obtain ⟨n, hn⟩ := h (U.comap f.toMonoidHom f.continuous)
  exact ⟨n, by rw [← map_pow]; exact hn⟩

/-- No surjectivity or injectivity is needed to transfer the relation. -/
theorem PowerPair.map (h : PowerPair σ τ) (f : G →ₜ* T) : PowerPair (f σ) (f τ) := by
  obtain ⟨a, m, he, hn⟩ := h.nontrivial
  exact ⟨map_pro f h.left, map_pro f h.right, map_power f h.power, a, m, map_power f he, hn⟩

/-- Procyclic containment of a conjugate is also inherited by continuous images. -/
theorem map_conjugate [IsTopologicalGroup G] [IsTopologicalGroup T] (f : G →ₜ* T) {g : G}
    (h : g * τ * g⁻¹ ∈ (Subgroup.zpowers τ).topologicalClosure) :
    f g * f τ * (f g)⁻¹ ∈ (Subgroup.zpowers (f τ)).topologicalClosure := by
  rw [← map_inv, ← map_mul, ← map_mul]
  change f _ ∈ closure (Subgroup.zpowers (f τ) : Set T)
  refine map_mem_closure f.continuous (show g * τ * g⁻¹ ∈ closure (Subgroup.zpowers τ : Set G)
    from h) ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i, (map_zpow f τ i).symm⟩

end Nyll.NeukirchUchida.Rigid
