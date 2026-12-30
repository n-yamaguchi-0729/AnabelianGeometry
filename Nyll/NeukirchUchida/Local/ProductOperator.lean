/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.Commutator
public import Nyll.NeukirchUchida.FiniteQuotient

/-! # Scalar commutants recover multiplication -/

public section

namespace Nyll.NeukirchUchida.Local

open GaloisLevel Rigidity

variable {K L A B : Type*} [Field K] [Field L] [NontriviallyNormedField A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- Conjugating multiplication by an element through the additive
bijection gives an operator defined over an open subgroup. -/
private theorem mul_operator (e : B ≃+ A)
    (he : ∀ (g : Gal(A/K)) (x : B), e (φ g x) = g (e x)) (b : B) :
    LocallyEquivariant K (e.toAddMonoidHom.comp
      ((AddMonoidHom.mulLeft b).comp e.symm.toAddMonoidHom)) := by
  let C := FiniteGaloisIntermediateField.adjoin L ({b} : Set B)
  obtain ⟨D, m⟩ := exists_match φ.symm C
  refine ⟨D, fun g hg x ↦ ?_⟩
  have hb : φ g b = b :=
    (IntermediateField.mem_fixingSubgroup_iff C.toIntermediateField (φ g)).mp
      ((m.symm.mem g).mp hg) b (FiniteGaloisIntermediateField.subset_adjoin L {b} rfl)
  have hx : e.symm (g x) = φ g (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  change e (b * e.symm (g x)) = g (e (b * e.symm x))
  rw [hx, ← he, map_mul (φ g), hb]

/-- A unital equivariant additive bijection preserving norms of products
is multiplicative as soon as the local commutant consists of scalars. -/
theorem mul_of_scalar (e : B ≃+ A) (hone : e 1 = 1)
    (he : ∀ (g : Gal(A/K)) (x : B), e (φ g x) = g (e x))
    (hn : ∀ x y : B, ‖e (x * y)‖ = ‖e x * e y‖)
    (hs : ∀ (f : A →+ A) (C : ℝ), LocallyEquivariant K f → 0 ≤ C →
      (∀ y, ‖f y‖ ≤ C * ‖y‖) → ∀ x, f x = x * f 1) (b x : B) :
    e (b * x) = e b * e x := by
  let f := e.toAddMonoidHom.comp ((AddMonoidHom.mulLeft b).comp e.symm.toAddMonoidHom)
  have hb (y : A) : ‖f y‖ ≤ ‖e b‖ * ‖y‖ := by
    change ‖e (b * e.symm y)‖ ≤ _
    rw [hn, e.apply_symm_apply, norm_mul]
  have h := hs f ‖e b‖ (mul_operator e he b) (norm_nonneg _) hb (e x)
  change e (b * e.symm (e x)) = e x * e (b * e.symm 1) at h
  rw [e.symm_apply_apply, e.symm_apply_eq.mpr hone.symm, mul_one, mul_comm (e x)] at h
  exact h

end Nyll.NeukirchUchida.Local
