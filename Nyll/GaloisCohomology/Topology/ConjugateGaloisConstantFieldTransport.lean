/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.ConjugatedConstantFieldComparison

/-! # Transport between conjugate absolute Galois groups of constant fields -/

public section

noncomputable section

open scoped Pointwise

namespace GaloisCohomology

/-- An exact conjugated comparison of the embedded constant groups supplies
both a coefficient-field isomorphism and continuous transport on the two
absolute Galois groups with that same arithmetic conjugation. -/
theorem exists_constantField_and_galoisEquiv_of_conjugate_ranges
    (k E F K : Type) [Field k] [Field E] [Field F] [Field K]
    [Algebra k E] [Algebra k F] [Algebra k K] [Algebra E K] [Algebra F K]
    [IsScalarTower k E K] [IsScalarTower k F K] [IsGalois k K]
    [FiniteDimensional k E] [FiniteDimensional k F] [IsAlgClosure E K] [IsAlgClosure F K]
    (α : Gal(K/k))
    (h : (MulAut.conj α) • (AlgEquiv.restrictScalarsHom k : Gal(K/E) →* Gal(K/k)).range =
      (AlgEquiv.restrictScalarsHom k : Gal(K/F) →* Gal(K/k)).range) :
    ∃ (e : E ≃ₐ[k] F) (D : Gal(K/E) ≃ₜ* Gal(K/F)),
      (∀ x, algebraMap F K (e x) = α (algebraMap E K x)) ∧
      ∀ z, (D z).restrictScalars k = α * z.restrictScalars k * α⁻¹ := by
  obtain ⟨e, he, _⟩ := exists_unique_algEquiv_of_galoisRestrictScalars_range_conj k E F K α h
  let A := (finiteExtensionGaloisOpenSubgroup k E K : Subgroup Gal(K/k))
  let B := (finiteExtensionGaloisOpenSubgroup k F K : Subgroup Gal(K/k))
  let c := MulAut.conj α
  have hc : A.map c.toMonoidHom = B := h
  let C : A ≃* B := (c.subgroupMap A).trans (MulEquiv.subgroupCongr hc)
  let u := finiteExtensionGaloisOpenSubgroupEquiv k E K
  let v := finiteExtensionGaloisOpenSubgroupEquiv k F K
  have hC (z : A) : (C z : Gal(K/k)) = α * (z : Gal(K/k)) * α⁻¹ := rfl
  have hCcont : Continuous C :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr
      ((IsTopologicalGroup.continuous_conj α).comp continuous_subtype_val)
  let d : Gal(K/E) ≃* Gal(K/F) := u.toMulEquiv.trans (C.trans v.symm.toMulEquiv)
  have hd : Continuous d := v.symm.continuous_toFun.comp (hCcont.comp u.continuous_toFun)
  let : CompactSpace Gal(K/E) :=
    (KummerTheory.absoluteGaloisClosureEquiv E K).symm.toHomeomorph.compactSpace
  let D : Gal(K/E) ≃ₜ* Gal(K/F) := {
    d with
    continuous_toFun := hd
    continuous_invFun := hd.continuous_symm_of_equiv_compact_to_t2 }
  refine ⟨e, D, he, fun z => ?_⟩
  have hz := congrArg (fun q : B => (q : Gal(K/k))) (v.apply_symm_apply (C (u z)))
  exact hz.trans (hC (u z))

end GaloisCohomology
