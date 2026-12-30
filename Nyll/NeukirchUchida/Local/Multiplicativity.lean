/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.ProductOperator
public import Nyll.NeukirchUchida.Local.Scalar

/-! # Multiplicative reconstruction from the additive isometry -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra L B]
    [IsSepClosure K A] [IsSepClosure L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- The additive reconstruction on the two separable closures is already
a field isomorphism. Multiplicativity follows by conjugating the multiplication
operators and applying the bounded commutant theorem. -/
theorem realization_of_additive (e : B ≃+ A) (hone : e 1 = 1)
    (he : ∀ (g : Gal(A/K)) (x : B), e (φ g x) = g (e x))
    (hn : let _ := ambientNorm K A
          ∀ x y : B, ‖e (x * y)‖ = ‖e x * e y‖) :
    ∃ f : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = f.symm (g (f x)) := by
  let := ambientNorm K A
  have hm := mul_of_scalar e hone he hn (bounded_scalar (K := K) (A := A))
  let f : B ≃+* A := { e with map_mul' := hm }
  exact ⟨f, fun g x ↦ f.eq_symm_apply.mpr (he g x)⟩

end Nyll.NeukirchUchida.Local
