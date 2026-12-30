/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Linear systems attached to square classes

The products of any two sections, scaled by the radicand, lie in one
fixed vector space. Evaluations factor as products of linear functionals.
The last property controls first-order variations of the products.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- A linear system for a radicand, with uniform ambient bounds and evaluations. -/
structure SquareSystem (r : ℕ) (V : Submodule k F) (s : Finset (V →ₗ[k] k)) (a : F) where
  /-- The space of sections for this radicand. -/
  W : Submodule k F
  /-- The section space is finite dimensional. -/
  finite : FiniteDimensional k W
  /-- Its dimension is independent of the radicand. -/
  dim : Module.finrank k W = r
  /-- Every product of two sections satisfies the common bound. -/
  mul : ∀ x y : W, a * x.val * y.val ∈ V
  /-- At a chosen point the product pairing is a square. -/
  factor : ∀ l ∈ s, ∃ g : W →ₗ[k] k, ∀ x y : W, l ⟨_, mul x y⟩ = g x * g y
  /-- Every first-order variation keeping the products bounded already
  lies in the same section space. -/
  tangent : ∀ x : Fin r → F, Submodule.span k (Set.range x) = W →
    ∀ y : Fin r → F, (∀ i j, a * x i * y j + a * x j * y i ∈ V) → ∀ i, y i ∈ W

end Nyll.NeukirchUchida.Horizontal
