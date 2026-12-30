module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.FiniteQuotientConjugacy
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GenusZeroCurveArithmeticKernelCenter
public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.GenusZero.PuncturedCurves.OuterInjectivity
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.PuncturedGenusZeroIsom

/-! # Reduction of full realization to an arithmetic automorphism -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u v w

/-- A geometric conjugator on the pro-`ell` metabelian quotient lifts to the original
geometric kernel and works in every target quotient through that reduction. -/
theorem exists_geometric_conjugator_of_proPMetabelian_factor
    {P Q : Type u} {Γ : Type v} {D : Type w}
    [Group P] [Group Q] [Group Γ] [Group D]
    [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    [TopologicalSpace Γ] [TopologicalSpace D]
    (ell : ℕ) [Fact ell.Prime] (p : P →ₜ* Γ) (q : Q →ₜ* Γ)
    [CompactSpace p.toMonoidHom.ker] [CompactSpace q.toMonoidHom.ker]
    (e f : OverQuotientEquiv p.toMonoidHom q.toMonoidHom)
    (h : GeometricInnerRelated
      (p := (arithmeticProPMetabelianProjection ell p).toMonoidHom)
      (q := (arithmeticProPMetabelianProjection ell q).toMonoidHom)
      (OverQuotientEquiv.proPMetabelian ell p q e) (OverQuotientEquiv.proPMetabelian ell p q f))
    (χ : Q →ₜ* D) (ψ : ArithmeticProPMetabelianQuotient ell q →ₜ* D)
    (hψ : ∀ g : Q, ψ (arithmeticProPMetabelianMk ell q g) = χ g) :
    ∃ c : q.toMonoidHom.ker, ∀ g : P, χ (f.val g) = χ ((c : Q) * e.val g * (c : Q)⁻¹) := by
  obtain ⟨b, hb, hconj⟩ := h
  obtain ⟨c, hc⟩ := arithmeticProPMetabelianMk_surjective ell q b
  have hcq : q c = 1 := by
    change arithmeticProPMetabelianProjection ell q b = 1 at hb
    rw [← hc, arithmeticProPMetabelianProjection_mk] at hb
    exact hb
  refine ⟨⟨c, hcq⟩, ?_⟩
  intro g
  let m := arithmeticProPMetabelianMk ell q
  have hq := hconj (arithmeticProPMetabelianMk ell p g)
  change m (f.val g) = b * m (e.val g) * b⁻¹ at hq
  have hquot : m (f.val g) = m (c * e.val g * c⁻¹) := by
    rw [map_mul, map_mul, map_inv, hc]
    exact hq
  exact (hψ _).symm.trans ((congrArg ψ hquot).trans (hψ _))

end AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

local instance compactFullOuterReductionKernel
    {G Γ : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : G →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- A marked full isomorphism determines a descended curve isomorphism via
the pro-ℓ metabelian reconstruction. Its remaining full comparison is an
arithmetic automorphism of the target whose retained reduction is geometric
inner. Full realization is equivalent to simultaneous conjugacy on the
finite quotients of the original target geometric kernel. -/
theorem exists_genusZeroFullOuter_residual
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    (X Y : GenusZeroHyperbolicCurve k)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X.toScheme) (y : Spec (.of Λ) ⟶ Y.toScheme)
    (ell : ℕ) [Fact ell.Prime] :
    let qX := arithmeticFundamentalGroupHom k (AlgebraicClosure k) X.toBase x
    let qY := arithmeticFundamentalGroupHom k (AlgebraicClosure k) Y.toBase y
    ∀ e : OverQuotientEquiv qX.toMonoidHom qY.toMonoidHom,
      ∃ (I : X.toScheme ≅ Y.toScheme) (_hI : I.hom ≫ Y.toBase = X.toBase)
        (eI : OverQuotientEquiv qX.toMonoidHom qY.toMonoidHom),
        FullOuterEquiv.mk eI.val = FullOuterEquiv.ofSchemeIso x y I ∧
        let a := eI.symm.trans e
        let aG := kernelContinuousMulEquiv a.val qY.toMonoidHom qY.toMonoidHom a.property
        GeometricInnerRelated
          (OverQuotientEquiv.refl (Y.metabelianMarking y ell).toMonoidHom)
          (a.proPMetabelian ell qY qY) ∧
        (FullOuterEquiv.ofSchemeIso x y I = FullOuterEquiv.mk e.val ↔
          ∀ U : OpenNormalSubgroup qY.toMonoidHom.ker, ∃ c : qY.toMonoidHom.ker,
            ∀ z : qY.toMonoidHom.ker, OpenNormalSubgroup.quotientProj U (aG z) =
              OpenNormalSubgroup.quotientProj U (c * z * c⁻¹)) := by
  intro qX qY e
  let : CompactSpace qX.toMonoidHom.ker := compactFullOuterReductionKernel qX
  let : CompactSpace qY.toMonoidHom.ker := compactFullOuterReductionKernel qY
  let eMeta := e.proPMetabelian ell qX qY
  obtain ⟨I, hI, _⟩ := existsUnique_genusZeroCurveIso_realizing k X Y x y ell eMeta
  obtain ⟨hIBase, hIMeta⟩ := hI
  obtain ⟨eI, hIFull⟩ := X.exists_markedRepresentative_of_schemeIso Y x y I hIBase
  refine ⟨I, hIBase, eI, hIFull, ?_⟩
  intro a aG
  have hCompose : eI.trans a = e := by
    change eI.trans (eI.symm.trans e) = e
    rw [← OverQuotientEquiv.trans_assoc, OverQuotientEquiv.self_trans_symm,
      OverQuotientEquiv.refl_trans]
  constructor
  · let eIMeta := eI.proPMetabelian ell qX qY
    let aMeta := a.proPMetabelian ell qY qY
    have hIRep : proPMetabelianOuterOfSchemeIso k X.toBase Y.toBase I hIBase x y ell =
        OuterEquiv.mk eIMeta :=
      proPMetabelianOuterOfSchemeIso_eq_mk_of_fullClass k X.toBase Y.toBase
        I hIBase x y ell inferInstance eI hIFull
    have hRelated : GeometricInnerRelated eIMeta eMeta :=
      (OuterEquiv.mk_eq_mk_iff eIMeta eMeta).1 (hIRep.symm.trans hIMeta)
    have hComposeMeta : eIMeta.trans aMeta = eMeta := by
      change (eI.proPMetabelian ell qX qY).trans (a.proPMetabelian ell qY qY) =
        e.proPMetabelian ell qX qY
      rw [← OverQuotientEquiv.proPMetabelian_trans ell qX qY qY eI a, hCompose]
    have hCancelMeta : eIMeta.symm.trans eMeta = aMeta := by
      rw [← hComposeMeta, ← OverQuotientEquiv.trans_assoc,
        OverQuotientEquiv.symm_trans_self, OverQuotientEquiv.refl_trans]
    have h := GeometricInnerRelated.comp
      (GeometricInnerRelated.refl eIMeta.symm) hRelated
    rw [OverQuotientEquiv.symm_trans_self, hCancelMeta] at h
    exact h
  · have hFinite := geometricInnerRelated_iff_geometric_finite_quotients
      (OverQuotientEquiv.refl qY.toMonoidHom) a (ContinuousMonoidHom.isClosed_ker qY)
      (Y.arithmeticKernel_center_eq_bot y)
    constructor
    · intro hFull
      obtain ⟨c, hc⟩ := (FullOuterEquiv.mk_eq_mk_iff eI.val e.val).1 (hIFull.trans hFull)
      have hcenter : Subgroup.center Gal(AlgebraicClosure k/k) = ⊥ :=
        center_eq_bot_of_isAbFaithful
          (AbFaithfulness.finitelyGenerated_charZero_isAbFaithful k inferInstance)
      have hRelated := geometricInnerRelated_of_conjugate_of_center_eq_bot qX qY
        (arithmeticFundamentalGroupHom_surjective k (AlgebraicClosure k) Y.toBase y) hcenter c hc
      have h := GeometricInnerRelated.comp (GeometricInnerRelated.refl eI.symm) hRelated
      rw [OverQuotientEquiv.symm_trans_self] at h
      exact hFinite.mp h
    · intro h
      have hFull := hFinite.mpr h
      have he := GeometricInnerRelated.comp (GeometricInnerRelated.refl eI) hFull
      rw [OverQuotientEquiv.trans_refl, hCompose] at he
      obtain ⟨c, _, hc⟩ := he
      exact hIFull.symm.trans ((FullOuterEquiv.mk_eq_mk_iff eI.val e.val).2 ⟨c, hc⟩)

/-- A candidate over the base field realizes a marked full isomorphism exactly when
its marked representative agrees up to geometric conjugacy on the geometric image
in every finite quotient of the original target arithmetic fundamental group. -/
theorem genusZeroFullOuter_eq_iff_arithmetic_finite_quotients
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    (X Y : GenusZeroHyperbolicCurve k)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X.toScheme) (y : Spec (.of Λ) ⟶ Y.toScheme)
    (I : X.toScheme ≅ Y.toScheme) :
    let qX := arithmeticFundamentalGroupHom k (AlgebraicClosure k) X.toBase x
    let qY := arithmeticFundamentalGroupHom k (AlgebraicClosure k) Y.toBase y
    ∀ (eI e : OverQuotientEquiv qX.toMonoidHom qY.toMonoidHom),
      FullOuterEquiv.mk eI.val = FullOuterEquiv.ofSchemeIso x y I →
      (FullOuterEquiv.ofSchemeIso x y I = FullOuterEquiv.mk e.val ↔
        ∀ V : OpenNormalSubgroup (π₁ᵉᵗ(y)), ∃ c : qY.toMonoidHom.ker,
          ∀ n : qX.toMonoidHom.ker, OpenNormalSubgroup.quotientProj V (e.val n) =
            OpenNormalSubgroup.quotientProj V ((c : π₁ᵉᵗ(y)) * eI.val n * (c : π₁ᵉᵗ(y))⁻¹)) := by
  intro qX qY eI e hI
  rw [← hI]
  have hfinite := geometricInnerRelated_iff_geometric_in_arithmetic_finite_quotients
    eI e (ContinuousMonoidHom.isClosed_ker qY) (Y.arithmeticKernel_center_eq_bot y)
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (FullOuterEquiv.mk_eq_mk_iff eI.val e.val).mp h
    have hcenter : Subgroup.center Gal(AlgebraicClosure k/k) = ⊥ :=
      center_eq_bot_of_isAbFaithful
        (AbFaithfulness.finitelyGenerated_charZero_isAbFaithful k inferInstance)
    exact hfinite.mp (geometricInnerRelated_of_conjugate_of_center_eq_bot qX qY
      (arithmeticFundamentalGroupHom_surjective k (AlgebraicClosure k) Y.toBase y)
      hcenter c hc)
  · intro h
    obtain ⟨c, _, hc⟩ := hfinite.mpr h
    exact (FullOuterEquiv.mk_eq_mk_iff eI.val e.val).mpr ⟨c, hc⟩

end AnabelianGeometry.WeightFiltration
