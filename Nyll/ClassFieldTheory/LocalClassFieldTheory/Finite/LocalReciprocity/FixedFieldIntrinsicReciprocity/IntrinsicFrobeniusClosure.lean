/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.IntrinsicFrobeniusQuotientTransport

/-!
# Intrinsic Frobenius closure comparison

This module compares the intrinsic and ambient Frobenius closures after
the quotient transport has been constructed.
-/

@[expose] public section

noncomputable section

namespace LocalClassFieldTheory

universe u

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped ValuativeRel

/-- Compute membership in a Frobenius closure before specializing the quotient carrier. -/
private theorem frobeniusClosure_mk_mem_iff_singleton
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : DegreeData G) (R : D.FiniteResidueAbstractField)
    (J : ClosedSubgroup G) (hJR : J.toSubgroup ≤ R.field.toSubgroup)
    [hJnormal : (extensionSubgroup R.field J hJR).Normal]
    (σ : D.FrobeniusElements R J hJR) (τ : R.field.toSubgroup) :
    (QuotientGroup.mk τ : R.field.toSubgroup ⧸ D.extensionInertiaWithin R.field J hJR) ∈
        (D.frobeniusClosure R J hJR σ).toSubgroup ↔
      (QuotientGroup.mk τ : R.field.toSubgroup ⧸ D.extensionInertiaWithin R.field J hJR) ∈
        (closedSubgroupGenerated ({σ.val} : Set
          (R.field.toSubgroup ⧸ D.extensionInertiaWithin R.field J hJR))).toSubgroup := by
  rw [DegreeData.frobeniusClosure, Set.range_unique]

/-- Membership in the intrinsic Frobenius closure, expressed either with the
residue datum's carrier or with the canonical fixed-field quotient. -/
theorem intrinsicFixedFieldFrobeniusClosure_mem_iff
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K/K))
    (J : ClosedSubgroup Gal(SeparableClosure K/K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    (e : intrinsicFixedFieldSeparableClosureEquiv K H)
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    let F := abstractFixedField K (SeparableClosure K) H.field
    let algF : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    let : SMul F (SeparableClosure F) := algF.toSMul
    let E := abstractRelativeFixedField K (SeparableClosure K) hJH
    let : FiniteDimensional K F :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    let : NontriviallyNormedField F :=
      finiteExtensionSpectralNormedField K F
    let : ValuativeRel F :=
      finiteExtensionSpectralValuativeRel K F
    let : IsNonarchimedeanLocalField F :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K F
    let : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        K (SeparableClosure K) H.field J hJH H.finite hJfinite
    let : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        K (SeparableClosure K) H.field J hJH hJnormal
    let i : E →ₐ[F] SeparableClosure F :=
      e.symm.toAlgHom.comp E.val
    let EI := finiteGaloisAbstractExtensionOfEmbedding F E i
    let RF :=
      (intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
        (localResidueDatum F)
    let _ : (EI.field.toSubgroup.subgroupOf RF.field.toSubgroup).Normal := EI.normal
    ∀ τ : (intrinsicAbstractBase F).toSubgroup,
      let τRF : RF.field.toSubgroup :=
        ⟨τ.val, by
          simpa only [RF, intrinsicFiniteAbstractBase,
            FiniteAbstractField.toFiniteResidueAbstractField] using τ.property⟩
      QuotientGroup.mk τRF ∈
          ((localResidueDatum F).frobeniusClosure
            RF EI.field EI.below σ).toSubgroup ↔
        (QuotientGroup.mk τ :
            intrinsicFixedFieldFrobeniusQuotient K H J hJH e) ∈
          (closedSubgroupGenerated
            ({σ.val} : Set
              (intrinsicFixedFieldFrobeniusQuotient
                K H J hJH e)) : Subgroup _) := by
  intro F algF smulF E reusedStructure4 reusedStructure5 reusedStructure6 reusedStructure7
    reusedStructure8 reusedStructure9 i EI RF _ τ τRF
  exact frobeniusClosure_mk_mem_iff_singleton
    (localResidueDatum F) RF EI.field EI.below (hJnormal := EI.normal) σ τRF

/-- Membership in the ambient Frobenius closure, expressed either with the
residue datum's carrier or with the canonical ambient quotient. -/
theorem ambientFixedFieldFrobeniusClosure_mem_iff
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K/K))
    (J : ClosedSubgroup Gal(SeparableClosure K/K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    (e : intrinsicFixedFieldSeparableClosureEquiv K H)
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    let F := abstractFixedField K (SeparableClosure K) H.field
    let algF : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    let : SMul F (SeparableClosure F) := algF.toSMul
    let E := abstractRelativeFixedField K (SeparableClosure K) hJH
    let : FiniteDimensional K F :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    let : NontriviallyNormedField F :=
      finiteExtensionSpectralNormedField K F
    let : ValuativeRel F :=
      finiteExtensionSpectralValuativeRel K F
    let : IsNonarchimedeanLocalField F :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K F
    let : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        K (SeparableClosure K) H.field J hJH H.finite hJfinite
    let : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        K (SeparableClosure K) H.field J hJH hJnormal
    let RH :=
      H.toFiniteResidueAbstractField (localResidueDatum K)
    let σH :=
      intrinsicFrobeniusElementToAmbientFixedField
        K H J hJH e σ
    let ψ := intrinsicBaseEquivAmbientFixedField K H e
    ∀ τ : (intrinsicAbstractBase F).toSubgroup,
      let ψτRH : RH.field.toSubgroup :=
        ⟨(ψ τ).val, by
          simpa only [RH,
            FiniteAbstractField.toFiniteResidueAbstractField] using
              (ψ τ).property⟩
      QuotientGroup.mk ψτRH ∈
          ((localResidueDatum K).frobeniusClosure
            RH J hJH σH).toSubgroup ↔
        (QuotientGroup.mk (ψ τ) :
            ambientFixedFieldFrobeniusQuotient K H J hJH) ∈
          (closedSubgroupGenerated
            ({σH.val} : Set
              (ambientFixedFieldFrobeniusQuotient
                K H J hJH)) : Subgroup _) := by
  intro F algF smulF E reusedStructure4 reusedStructure5 reusedStructure6 reusedStructure7
    reusedStructure8 reusedStructure9 RH σH ψ τ ψτRH
  exact frobeniusClosure_mk_mem_iff_singleton
    (localResidueDatum K) RH J hJH (hJnormal := hJnormal) σH ψτRH

/-- The canonical fixed-field quotient equivalence maps the intrinsic
Frobenius closure into the ambient Frobenius closure. -/
theorem intrinsicFixedFieldFrobeniusClosure_le_ambientFixedField
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K/K))
    (J : ClosedSubgroup Gal(SeparableClosure K/K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)] :
    let F := abstractFixedField K (SeparableClosure K) H.field
    let algF : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    let : SMul F (SeparableClosure F) := algF.toSMul
    ∀ (e : intrinsicFixedFieldSeparableClosureEquiv K H)
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e)
    (q : intrinsicFixedFieldFrobeniusQuotient K H J hJH e),
    q ∈
      (closedSubgroupGenerated
        ({σ.val} : Set
          (intrinsicFixedFieldFrobeniusQuotient
            K H J hJH e)) : Subgroup _) →
    intrinsicFrobeniusQuotientContinuousEquivAmbientFixedField
        K H J hJH e q ∈
      (closedSubgroupGenerated
        ({(intrinsicFrobeniusElementToAmbientFixedField
            K H J hJH e σ).val} : Set
          (ambientFixedFieldFrobeniusQuotient
            K H J hJH)) : Subgroup _) := by
  intro F algF smulF e σ q hq
  let ξ :=
    intrinsicFrobeniusQuotientContinuousEquivAmbientFixedField
      K H J hJH e
  let σH :=
    intrinsicFrobeniusElementToAmbientFixedField
      K H J hJH e σ
  let ξHom :=
    ContinuousMonoidHom.ofClass ξ
  have hmap :=
    map_mem_closedSubgroupGenerated_singleton
      ξHom σ.val hq
  change
    ξ q ∈
      (closedSubgroupGenerated
        ({ξ σ.val} : Set
          (ambientFixedFieldFrobeniusQuotient
            K H J hJH)) : Subgroup _) at hmap
  have hξσ : ξ σ.val = σH.val :=
    (intrinsicFrobeniusElementToAmbientFixedField_val
      K H J hJH e σ).symm
  simpa only [hξσ] using hmap

/-- A continuous multiplicative equivalence reflects membership in the closed
subgroup generated by a singleton, after identifying both the generator and
the tested element. -/
theorem
    continuousMulEquiv_preimage_mem_closedSubgroupGenerated_singleton_of_eq
    {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    (ξ : G₁ ≃ₜ* G₂) (x q : G₁) (x' q' : G₂)
    (hx : ξ x = x') (hq : ξ q = q')
    (h : q' ∈
      (closedSubgroupGenerated ({x'} : Set G₂) : Subgroup G₂)) :
    q ∈
      (closedSubgroupGenerated ({x} : Set G₁) : Subgroup G₁) := by
  subst x'
  subst q'
  have hmap :=
    map_mem_closedSubgroupGenerated_singleton
      (ContinuousMonoidHom.ofClass ξ.symm)
      (ξ x) h
  change
    ξ.symm (ξ q) ∈
      (closedSubgroupGenerated
        ({ξ.symm (ξ x)} : Set G₁) : Subgroup G₁) at hmap
  simpa only [ξ.symm_apply_apply] using hmap

/-- The canonical fixed-field quotient equivalence pulls the ambient
Frobenius closure back into the intrinsic Frobenius closure. -/
theorem ambientFixedFieldFrobeniusClosure_le_intrinsicFixedField
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K/K))
    (J : ClosedSubgroup Gal(SeparableClosure K/K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)] :
    let F := abstractFixedField K (SeparableClosure K) H.field
    let algF : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    let : SMul F (SeparableClosure F) := algF.toSMul
    ∀ (e : intrinsicFixedFieldSeparableClosureEquiv K H)
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e)
    (q : intrinsicFixedFieldFrobeniusQuotient K H J hJH e),
    intrinsicFrobeniusQuotientContinuousEquivAmbientFixedField
          K H J hJH e q ∈
        (closedSubgroupGenerated
          ({(intrinsicFrobeniusElementToAmbientFixedField
              K H J hJH e σ).val} : Set
            (ambientFixedFieldFrobeniusQuotient
              K H J hJH)) : Subgroup _) →
    q ∈
      (closedSubgroupGenerated
        ({σ.val} : Set _) : Subgroup _) := by
  intro F algF smulF e σ q hq
  let ξ :=
    intrinsicFrobeniusQuotientContinuousEquivAmbientFixedField
      K H J hJH e
  let σH :=
    intrinsicFrobeniusElementToAmbientFixedField
      K H J hJH e σ
  have hξσ : ξ σ.val = σH.val :=
    (intrinsicFrobeniusElementToAmbientFixedField_val
      K H J hJH e σ).symm
  have hξq : ξ q = ξ q := rfl
  exact
    continuousMulEquiv_preimage_mem_closedSubgroupGenerated_singleton_of_eq
      ξ σ.val q σH.val (ξ q) hξσ hξq hq

/-- The canonical fixed-field quotient equivalence identifies the intrinsic
and ambient Frobenius closures. -/
theorem intrinsicFrobeniusClosure_iff_ambientFixedField
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K/K))
    (J : ClosedSubgroup Gal(SeparableClosure K/K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)] :
    let F := abstractFixedField K (SeparableClosure K) H.field
    let algF : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    let : SMul F (SeparableClosure F) := algF.toSMul
    ∀ (e : intrinsicFixedFieldSeparableClosureEquiv K H)
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e)
    (q : intrinsicFixedFieldFrobeniusQuotient K H J hJH e),
    q ∈
        (closedSubgroupGenerated
          ({σ.val} : Set
            (intrinsicFixedFieldFrobeniusQuotient
              K H J hJH e)) : Subgroup _) ↔
      intrinsicFrobeniusQuotientContinuousEquivAmbientFixedField
          K H J hJH e q ∈
        (closedSubgroupGenerated
          ({(intrinsicFrobeniusElementToAmbientFixedField
              K H J hJH e σ).val} : Set
            (ambientFixedFieldFrobeniusQuotient
              K H J hJH)) : Subgroup _) := by
  intro F algF smulF e σ q
  exact
    ⟨intrinsicFixedFieldFrobeniusClosure_le_ambientFixedField
        K H J hJH e σ q,
      ambientFixedFieldFrobeniusClosure_le_intrinsicFixedField
        K H J hJH e σ q⟩

end LocalClassFieldTheory
