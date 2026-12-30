/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Analysis.Normed.Field.Ultra

/-! # Local equivariance and commutators with scalars -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Local.Rigidity

open IntermediateField IsUltrametricDist

variable {K A : Type*} [Field K] [NontriviallyNormedField A] [IsUltrametricDist A]
    [Algebra K A] [IsGalois K A]

/-- Commutator of an additive endomorphism with multiplication by a scalar. -/
def commutatorMap (f : A →+ A) (a : A) : A →+ A where
  toFun y := f (a * y) - a * f y
  map_zero' := by rw [mul_zero, map_zero, mul_zero, sub_zero]
  map_add' x y := by rw [mul_add, map_add, map_add, mul_add]; abel

/-- Equivariance over some finite extension of the base. -/
def LocallyEquivariant (K : Type*) [Field K] [Algebra K A] (f : A →+ A) : Prop :=
  ∃ E : FiniteGaloisIntermediateField K A, ∀ g ∈ E.fixingSubgroup,
    ∀ x : A, f (g x) = g (f x)

variable {f : A →+ A} {C : ℝ}

omit [IsUltrametricDist A] in
/-- A scalar commutator is equivariant after enlarging the finite field
to contain the scalar. -/
theorem LocallyEquivariant.commutator (hf : LocallyEquivariant K f) (a : A) :
    LocallyEquivariant K (commutatorMap f a) := by
  obtain ⟨E, he⟩ := hf
  let F := FiniteGaloisIntermediateField.adjoin K {a}
  refine ⟨E ⊔ F, fun g hg x ↦ ?_⟩
  have hg₁ : g ∈ E.fixingSubgroup := fixingSubgroup_le
    (show E.toIntermediateField ≤ (E ⊔ F).toIntermediateField from
      show E ≤ E ⊔ F from le_sup_left) hg
  have ha : g a = a := (IntermediateField.mem_fixingSubgroup_iff
    (E ⊔ F).toIntermediateField g).mp hg a
    ((show F.toIntermediateField ≤ (E ⊔ F).toIntermediateField from
      show F ≤ E ⊔ F from le_sup_right)
      (FiniteGaloisIntermediateField.subset_adjoin K {a} rfl))
  change f (a * g x) - a * f (g x) = g (f (a * x) - a * f x)
  rw [map_sub, ← he g hg₁, map_mul g, ha, map_mul g, ha, he g hg₁]

/-- A single uniform gain, independent of the extension on which a map
is equivariant. -/
def Gain (K A : Type*) [Field K] [NontriviallyNormedField A] [Algebra K A]
    (ρ : ℝ) : Prop :=
  ∀ (f : A →+ A) (C : ℝ), LocallyEquivariant K f → 0 ≤ C →
    (∀ x, ‖f x‖ ≤ C * ‖x‖) →
    ∀ a : A, ‖a‖ ≤ 1 → ∀ y, ‖commutatorMap f a y‖ ≤ ρ * C * ‖y‖

end Nyll.NeukirchUchida.Local.Rigidity
