/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Tower

/-! # Parameter lifts over the localized coefficient ring -/

@[expose] public section

namespace AnabelianGeometry.WeightFiltration

/-- A section obtained over the original coefficient ring still lifts the
residue parameter over the localized coefficient ring. Commutation with
localized coefficients follows from the uniqueness of the localization map. -/
theorem exists_parameterAlgHom_lifting_residue_after_localization
    {T R D A κ : Type*} [CommRing T] [CommRing R] [CommRing D] [CommRing A] [CommRing κ]
    [Algebra T R] [Algebra T D] [Algebra T A] [Algebra R D] [Algebra R A]
    [Algebra R κ] [Algebra A κ] [IsScalarTower T R D] [IsScalarTower T R A]
    [IsScalarTower R A κ] (M : Submonoid T) [IsLocalization M R]
    (v : D →ₐ[R] κ) (z : D →+* A)
    (hOriginal : z.comp (algebraMap T D) = algebraMap T A)
    (hResidue : (algebraMap A κ).comp z = v.toRingHom) :
    ∃ u : D →ₐ[R] A, u.toRingHom = z ∧ ((Algebra.ofId A κ).restrictScalars R).comp u = v := by
  have hBase : z.comp (algebraMap R D) = algebraMap R A := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro t
    change z (algebraMap R D (algebraMap T R t)) = algebraMap R A (algebraMap T R t)
    rw [← IsScalarTower.algebraMap_apply T R D, ← IsScalarTower.algebraMap_apply T R A]
    exact RingHom.congr_fun hOriginal t
  let u : D →ₐ[R] A := { toRingHom := z, commutes' := RingHom.congr_fun hBase }
  refine ⟨u, rfl, AlgHom.toRingHom_injective ?_⟩
  exact hResidue

end AnabelianGeometry.WeightFiltration
