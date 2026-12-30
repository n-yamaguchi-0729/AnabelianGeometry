/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.GenericFamily
public import Mathlib.Algebra.Field.ZMod

/-! # Independent reductions in positive characteristic -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {K A : Type*} [Field K] [Field A] {d : ℕ} (p : ℕ) [Fact p.Prime]

/-- A fixed tuple of functions survives as independent coordinates
at a place. The finite prime field is included in its residue field. -/
def IndependentAt (V : ValuationSubring A) (t : Fin d → A) : Prop :=
  ∃ _ : Algebra (ZMod p) (ResidueField V), ∃ s : Fin d → V, (∀ j, (s j : A) = t j) ∧
    AlgebraicIndependent (ZMod p) (fun j ↦ residue V (s j))

/-- An independent tuple in a coefficient field remains independent
upon specialization at any place trivial on that field. -/
theorem independentAt_of_field [Algebra (ZMod p) K] (f : K →+* A)
    {V : ValuationSubring A} (h : ∀ x, f x ∈ V)
    {x : Fin d → K} (hi : AlgebraicIndependent (ZMod p) x) :
    IndependentAt p V (f ∘ x) := by
  let g := (residue V).comp (f.codRestrict V h)
  let _ : Algebra (ZMod p) (ResidueField V) := (g.comp (algebraMap (ZMod p) K)).toAlgebra
  let g' : K →ₐ[ZMod p] ResidueField V := { toRingHom := g, commutes' _ := rfl }
  exact ⟨inferInstance, (f.codRestrict V h) ∘ x, fun _ ↦ rfl, hi.map' (f := g') g.injective⟩

end Nyll.NeukirchUchida.Positive
