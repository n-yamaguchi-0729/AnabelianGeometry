/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.OpenUpper
public import Nyll.NeukirchUchida.Local.Absolute

/-! # Functoriality of the finite upper tests -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory GaloisLevel IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- Field conjugation is filtered for any models of the two extensions. -/
theorem finiteUpper_of_realization (e : B ≃+* A)
    (he : ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x))) : FiniteUpper φ :=
  fun m ↦ map_upper (m.restrict e he) m.equiv (m.restrict_apply e he)

/-- Inverting the group isomorphism preserves all finite tests. -/
theorem FiniteUpper.symm (h : FiniteUpper φ) : FiniteUpper φ.symm := by
  intro D C m
  rw [upperAt_iff_lower]
  intro s g
  have h' := (upperAt_iff_lower m.symm).mp (h m.symm) s (φ.symm g)
  rw [φ.symm.symm_apply_apply] at h'
  exact h'.symm

variable {M R : Type*} [Field M] [Field R] [Algebra M R] [IsGalois M R]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    {ψ : Gal(B/L) ≃ₜ* Gal(R/M)}

/-- Composition preserves all finite tests, using at each end the
quotient matched to the same middle field. -/
theorem FiniteUpper.trans (h : FiniteUpper φ) (k : FiniteUpper ψ) :
    FiniteUpper (φ.trans ψ) := by
  intro D C m
  obtain ⟨X, r⟩ := exists_match φ D
  have t : Matches ψ X C := by
    unfold Matches
    rw [← show D.fixingSubgroup.map φ.toMulEquiv.toMonoidHom = X.fixingSubgroup from r,
      Subgroup.map_map]
    exact m
  rw [upperAt_iff_lower]
  intro s g
  exact ((upperAt_iff_lower r).mp (h r) s g).trans
    ((upperAt_iff_lower t).mp (k t) s (φ g))

/-- For the standard closures the finite tests are the absolute condition. -/
theorem finiteUpper_iff {ξ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)} :
    FiniteUpper ξ ↔ PreservesUpper ξ := preservesUpper_iff_finite.symm

end Nyll.NeukirchUchida.Local
