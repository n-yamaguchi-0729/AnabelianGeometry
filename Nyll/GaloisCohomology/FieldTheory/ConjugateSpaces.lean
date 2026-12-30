/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Finiteness.Basic

/-! # Bounded spaces of conjugates in an algebraic extension -/

public section

universe u

open IntermediateField

namespace FieldTheory

variable {E : Type u} [Field E]

private theorem finite_conjugates {F : Type*} [Field F] [Algebra F E] [Algebra.IsAlgebraic F E]
    (x : E) :
    (Set.range fun g : Gal(E/F) ↦ g x).Finite := by
  let D := adjoin F ({x} : Set E)
  have : FiniteDimensional F D := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let y : D := ⟨x, mem_adjoin_simple_self _ _⟩
  apply (Set.finite_range fun f : D →ₐ[F] E ↦ f y).subset
  rintro _ ⟨g, rfl⟩
  exact ⟨g.toAlgHom.comp D.val, rfl⟩

/-- The conjugates of a finite-dimensional space over the algebraic
constants all lie in a common finite-dimensional space, even when the
extension of the constants is infinite. -/
theorem exists_fg_conjugates {k : Type*} [Field k] [Algebra k E] (F : Type*) [Field F]
    [Algebra k F] [Algebra F E] [IsScalarTower k F E] [Algebra.IsAlgebraic F E]
    {W : Submodule (algebraicClosure k E) E} (hW : W.FG) :
    ∃ V : Submodule (algebraicClosure k E) E,
      V.FG ∧ ∀ (g : Gal(E/F)) (x : E), x ∈ W → g x ∈ V := by
  obtain ⟨s, rfl⟩ := hW
  have hs := s.finite_toSet.biUnion fun x _ ↦ finite_conjugates (F := F) x
  refine ⟨_, Submodule.fg_span hs, ?_⟩
  intro g x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨x, hx, g, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def, map_mul]
    have h := Submodule.smul_mem _ ((g.restrictScalars k).algebraicClosure a) hx
    rw [Algebra.smul_def] at h
    exact h

end FieldTheory
