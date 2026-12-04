/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.FiniteExtensionGalois

/-! # Constant fields with conjugate absolute Galois ranges -/

public section

noncomputable section

open scoped Pointwise

namespace GaloisCohomology

/-- The conjugated comparison of the two scalar restriction ranges
identifies the two actual constant fields, compatibly with their specified
coefficient embeddings after the same conjugation. -/
theorem exists_unique_algEquiv_of_galoisRestrictScalars_range_conj
    (k E F K : Type) [Field k] [Field E] [Field F] [Field K]
    [Algebra k E] [Algebra k F] [Algebra k K] [Algebra E K] [Algebra F K]
    [IsScalarTower k E K] [IsScalarTower k F K] [IsGalois k K]
    (α : Gal(K/k))
    (h : (MulAut.conj α) • (AlgEquiv.restrictScalarsHom k : Gal(K/E) →* Gal(K/k)).range =
      (AlgEquiv.restrictScalarsHom k : Gal(K/F) →* Gal(K/k)).range) :
    ∃! e : E ≃ₐ[k] F, ∀ x, algebraMap F K (e x) = α (algebraMap E K x) := by
  let f : E →ₐ[k] K := IsScalarTower.toAlgHom k E K
  let g : F →ₐ[k] K := IsScalarTower.toAlgHom k F K
  let f' := α.toAlgHom.comp f
  have hFix : f'.fieldRange.fixingSubgroup = g.fieldRange.fixingSubgroup := by
    change (α.toAlgHom.comp f).fieldRange.fixingSubgroup = g.fieldRange.fixingSubgroup
    rw [← f.map_fieldRange, IsGalois.map_fixingSubgroup f.fieldRange α]
    rw [galoisRestrictScalars_range, galoisRestrictScalars_range] at h
    exact h
  have hRange : f'.fieldRange = g.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup f'.fieldRange,
      ← InfiniteGalois.fixedField_fixingSubgroup g.fieldRange, hFix]
  let e : E ≃ₐ[k] F :=
    (f'.equivFieldRange.trans (IntermediateField.equivOfEq hRange)).trans
      g.equivFieldRange.symm
  have he (x : E) : g (e x) = f' x := by
    have hv := congrArg (fun z : g.fieldRange => (z : K))
      (g.equivFieldRange.apply_symm_apply
        (IntermediateField.equivOfEq hRange (f'.equivFieldRange x)))
    simpa only [e, AlgEquiv.trans_apply, AlgHom.equivFieldRange_apply_coe,
      IntermediateField.equivOfEq_apply] using hv
  refine ⟨e, he, fun e' he' => ?_⟩
  apply AlgEquiv.ext
  intro x
  exact g.injective ((he' x).trans (he x).symm)

end GaloisCohomology
