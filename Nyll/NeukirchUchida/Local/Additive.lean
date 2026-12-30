/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.LevelFunctions

/-! # Galois-equivariant additive reconstruction on the separable closure -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

open GaloisLevel

variable {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra L B]
    [IsSepClosure K A] [IsSepClosure L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {D : FiniteGaloisIntermediateField K A} {C : FiniteGaloisIntermediateField L B}

open Filter IntermediateField
open scoped Topology

private theorem mul_on_level {m : Matches φ D C} (e : AdditiveAt m) (x y : C) :
    let _ := ambientNorm K A
    ‖(e.iso (x * y) : A)‖ = ‖(e.iso x : A) * (e.iso y : A)‖ := by
  apply (levelValue_eq D.toIntermediateField.val (e.iso (x * y)) (e.iso x * e.iso y)).mp
  rw [e.value, map_mul, map_mul, e.value, e.value]

/-- Multiplicativity of the values holds on the full closure. -/
theorem IsAdditiveOnLevels.norm_mul {f : B → A} (hf : IsAdditiveOnLevels φ f) (x y : B) :
    let _ := ambientNorm K A
    ‖f (x * y)‖ = ‖f x * f y‖ := by
  intro normA
  obtain ⟨_, C, _, e, hx, hy, he⟩ := hf.pair x y
  let z : C := ⟨x, hx⟩
  let w : C := ⟨y, hy⟩
  change ‖f ((z * w : C) : B)‖ = ‖f z * f w‖
  rw [he, he, he]
  exact mul_on_level e z w

/-- The resulting additive map intertwines the given Galois actions
and is multiplicative after applying the spectral norm. -/
theorem FiniteUpper.additive (h : FiniteUpper φ) :
    let _ := ambientNorm K A
    ∃ e : B ≃+ A, e 1 = 1 ∧ (∀ (g : Gal(A/K)) (x : B), e (φ g x) = g (e x)) ∧
      ∀ x y : B, ‖e (x * y)‖ = ‖e x * e y‖ := by
  intro normA
  obtain ⟨f, hf⟩ := h.common_function
  exact ⟨⟨Equiv.ofBijective f hf.bijective, hf.add⟩, hf.one, hf.action, hf.norm_mul⟩

end Nyll.NeukirchUchida.Local
