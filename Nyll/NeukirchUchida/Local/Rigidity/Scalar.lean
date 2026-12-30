/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.Uniform

/-! # Rigidity of bounded additive operators over algebraic local extensions -/

public section

namespace Nyll.NeukirchUchida.Local.Rigidity

open IntermediateField IsUltrametricDist

variable {K A : Type*} [Field K] [NontriviallyNormedField A] [IsUltrametricDist A]
    [Algebra K A] [IsGalois K A]
    {f : A →+ A} {C ρ θ : ℝ}

variable [IsSepClosed A]

/-- Enlarge the field of equivariance to contain the argument, the
scalar and the chosen scale. The bound does not depend on that choice. -/
theorem gain_of_parameters
    (hu : ∀ E : FiniteGaloisIntermediateField K A, ∃ π : E, Parameter E A π)
    {p : ℕ} (hp : p.Prime) (hp' : ‖(p : A)‖ < 1)
    (d : A) (hd₀ : 0 < ‖d‖) (hd : ‖d‖ < 1) (hs : ‖(p : A)‖ ≤ ‖d‖ ^ (3 * p ^ 2)) :
    Gain K A ‖d‖ := by
  intro f C hf hC hb a ha y
  obtain ⟨D, hD⟩ := hf
  let s : Set A := {a, y, d}
  have : Finite s := by unfold s; infer_instance
  let F := FiniteGaloisIntermediateField.adjoin K s
  let E := D ⊔ F
  have h₁ : D.toIntermediateField ≤ E.toIntermediateField :=
    show D ≤ E from le_sup_left
  have h₂ : F.toIntermediateField ≤ E.toIntermediateField :=
    show F ≤ E from le_sup_right
  have hm : s ⊆ E.toIntermediateField := fun x hx ↦
    h₂ (FiniteGaloisIntermediateField.subset_adjoin K s hx)
  have he (g : Gal(A/E)) (x : A) : f (g x) = g (f x) :=
    hD (g.restrictScalars K)
      (fixingSubgroup_le h₁ (E.toIntermediateField.fixingSubgroupEquiv.symm g).property) x
  obtain ⟨π, hπ⟩ := hu E
  exact uniform_bound hp hp' hπ f he hC hb
    ⟨a, hm (Or.inl rfl)⟩ ⟨y, hm (Or.inr (Or.inl rfl))⟩
    ⟨d, hm (Or.inr (Or.inr rfl))⟩ ha hd₀ hd hs

/-- A bounded additive operator commuting with an open subgroup is a
scalar. Only a small residue prime and discreteness on the finite levels
are needed, with no restriction on the absolute ramification index. -/
theorem scalar
    (hu : ∀ E : FiniteGaloisIntermediateField K A, ∃ π : E, Parameter E A π)
    {p : ℕ} (hp : p.Prime) (hp' : ‖(p : A)‖ < 1)
    (hf : LocallyEquivariant K f) (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C * ‖x‖)
    (x : A) : f x = x * f 1 :=
  scalar_of_integral f (vanish_of_gains hp' (Nat.mul_pos (by decide : 0 < 3) (pow_pos hp.pos 2))
    (gain_of_parameters hu hp hp') hf hC hb) x

end Nyll.NeukirchUchida.Local.Rigidity
