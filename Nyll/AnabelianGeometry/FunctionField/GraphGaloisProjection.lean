/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Nyll.AlgebraicCurves.Places.Restriction.AlgEquivSmulEqRestrictEq
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictAlongSurjective
public import Nyll.AnabelianGeometry.FunctionField.GraphPersistence

/-! # Lifting points through the conjugate projections of a Galois cover -/

public section

universe u

open AlgebraicCurve

namespace AnabelianGeometry.FunctionField

variable {K R F L : Type u} [Field K] [Field R] [Algebra K R]
  [Field F] [Algebra K F] [Algebra R F] [IsScalarTower K R F]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower K R L]
  [FiniteDimensional R L] [IsGalois R L]

variable (K) in
/-- Each intermediate projection of a finite Galois cover is finite Galois. -/
theorem galois_projection (f : F →ₐ[R] L) :
    (f.restrictScalars K).toRingHom.IsIntegral ∧ FiniteAlong K (f.restrictScalars K) ∧
    SeparableAlong K (f.restrictScalars K) ∧
    @IsGalois F _ L _ (algebraAlong (f.restrictScalars K)) := by
  let : Algebra F L := algebraAlong (f.restrictScalars K)
  have : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq fun b => (f.commutes b).symm
  have : FiniteDimensional F L := .of_restrictScalars_finite R _ _
  have : IsGalois F L := IsGalois.tower_top_of_isGalois R F L
  exact ⟨fun z => Algebra.IsIntegral.isIntegral (R := F) z, ‹FiniteDimensional F L›,
    ‹IsGalois F L›.to_isSeparable, ‹IsGalois F L›⟩

variable [FiniteDimensional R F]

omit [FiniteDimensional R L] in
/-- Two successive place restrictions agree with the direct restriction to
the parameter field. -/
theorem restrict_projection (f : F →ₐ[R] L)
    (hf : (f.restrictScalars K).toRingHom.IsIntegral) (W : Place K L) :
    (W.restrictAlong (f.restrictScalars K) hf).restrict R = W.restrict R := by
  apply Place.ext
  refine SetLike.ext fun z => ?_
  change f (algebraMap R F z) ∈ W.toValuationSubring ↔ algebraMap R L z ∈ W.toValuationSubring
  rw [f.commutes]

/-- Above a fixed point of the parameter line, all choices of the projected
place arise by running over the conjugate embeddings. -/
theorem exists_conjugate_projection (f : F →ₐ[R] L)
    (hi : ∀ σ : L ≃ₐ[R] L, ((σ.toAlgHom.comp f).restrictScalars K).toRingHom.IsIntegral)
    (W : Place K L) (P : Place K F) (he : P.restrict R = W.restrict R) :
    ∃ σ : L ≃ₐ[R] L,
      W.restrictAlong ((σ.toAlgHom.comp f).restrictScalars K) (hi σ) = P := by
  obtain ⟨hf, hfin, hsep, -⟩ := galois_projection K f
  obtain ⟨V, hv⟩ := Place.restrictAlong_surjective (f.restrictScalars K) hf hfin hsep P
  change V.restrictAlong (f.restrictScalars K) hf = P at hv
  have h : V.restrict R = W.restrict R := by
    rw [← restrict_projection f hf, hv, he]
  obtain ⟨σ, hσ⟩ := Place.exists_algEquiv_smul_eq_of_restrict_eq W V h
  refine ⟨σ.symm, ?_⟩
  rw [← hv, ← hσ]
  apply Place.ext
  refine SetLike.ext fun z => ?_
  exact (Place.mem_galois_smul_iff σ W (f z)).symm

end AnabelianGeometry.FunctionField
