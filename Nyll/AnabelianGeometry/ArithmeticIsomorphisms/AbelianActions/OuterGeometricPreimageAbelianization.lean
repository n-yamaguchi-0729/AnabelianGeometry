module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.OuterUnivFirstAbelianComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticAbelian
public import Nyll.ProCGroups.Abelian.CofinalPreimageDetection

/-! # Geometric abelianization in the open arithmetic preimages -/

@[expose] public section

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u v

variable (sigma : Set ℕ)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [TotallyDisconnectedSpace P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]

variable [CompactSpace P]

/-- The geometric abelian quotient projects to the original
full arithmetic abelianization through its actual intrinsic first quotient. -/
noncomputable def outerUnivGeometricToOriginalAbelianization :
    AbelianProSigmaQuotient Set.univ π.toMonoidHom.ker →ₜ*
      TopologicalAbelianization P := by
  let E := (arithmeticProjection sigma Set.univ π).toMonoidHom.ker
  let f : E →ₜ* TopologicalAbelianization P :=
    { toMonoidHom := (outerUnivFirstToOriginalAbelianization sigma π).toMonoidHom.comp
        ((arithmeticFirstMk E).toMonoidHom.comp E.subtype)
      continuous_toFun := (outerUnivFirstToOriginalAbelianization sigma π).continuous.comp
        ((arithmeticFirstMk E).continuous.comp continuous_subtype_val) }
  exact (TopologicalAbelianization.lift f).comp
    (ContinuousMonoidHom.toContinuousMonoidHom
      (abelianGeometricKernelEquiv sigma Set.univ π))

/-- The projection sends every original geometric representative to its
class in the original full arithmetic abelianization. -/
theorem outerUnivGeometricToOriginalAbelianization_apply_mk (d : π.toMonoidHom.ker) :
    outerUnivGeometricToOriginalAbelianization sigma π
        (AbelianProSigmaQuotient.mk Set.univ π.toMonoidHom.ker d) =
      TopologicalAbelianization.mk P d.val := by
  simp only [outerUnivGeometricToOriginalAbelianization, ContinuousMonoidHom.coe_comp,
    Function.comp_apply, ContinuousMonoidHom.coe_coe, abelianGeometricKernelEquiv_apply_mk,
    TopologicalAbelianization.lift_apply_mk]
  exact outerUnivFirstToOriginalAbelianization_apply_mk sigma π d.val


section ConstantPreimage

open AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] arithmeticPreimage_compactSpace restrictedGeometric_compactSpace

variable (G : OpenSubgroup Γ)

/-- The original mixed geometric kernel maps to each actual first
arithmetic preimage through the same original mixed-to-first projection. -/
noncomputable def outerUnivGeometricFirstPreimageMap :
    (arithmeticProjection sigma Set.univ π).toMonoidHom.ker →ₜ*
      arithmeticPreimage (arithmeticFirstProjection π) G := by
  let E := (arithmeticProjection sigma Set.univ π).toMonoidHom.ker
  let H := arithmeticPreimage (arithmeticFirstProjection π) G
  let q := (MixedAbelianProSigma.firstProjection π.toMonoidHom.ker sigma).comp
    (ContinuousMonoidHom.toContinuousMonoidHom
      (outerUnivArithmeticEquiv sigma π.toMonoidHom.ker))
  have hq (d : E) : q d.val ∈ H := by
    have h := congrArg (fun f => f
      (outerUnivArithmeticEquiv sigma π.toMonoidHom.ker d.val))
        (MixedAbelianProSigma.arithmeticFirstProjection_comp_firstProjection sigma π)
    have hd : arithmeticFirstProjection π (q d.val) = 1 :=
      h.trans ((outerUnivArithmeticEquiv_over_base sigma π d.val).trans d.property)
    change arithmeticFirstProjection π (q d.val) ∈ G
    rw [hd]
    exact G.one_mem
  exact
    { toMonoidHom := (q.toMonoidHom.comp E.subtype).codRestrict H.toSubgroup hq
      continuous_toFun := (q.continuous.comp continuous_subtype_val).subtype_mk hq }

omit [CompactSpace P] in
/-- The first-preimage map retains each literal original geometric representative. -/
theorem outerUnivGeometricFirstPreimageMap_apply_mk (d : π.toMonoidHom.ker) :
    (outerUnivGeometricFirstPreimageMap sigma π G
      (geometricKernelMap sigma Set.univ π d)).val =
        arithmeticFirstMk π.toMonoidHom.ker d.val := by
  change MixedAbelianProSigma.firstProjection π.toMonoidHom.ker sigma
    (outerUnivArithmeticEquiv sigma π.toMonoidHom.ker
      (arithmeticMk sigma Set.univ π.toMonoidHom.ker d.val)) = _
  rw [outerUnivArithmeticEquiv_apply_mk, MixedAbelianProSigma.firstProjection_apply_mk]

/-- The fixed original geometric abelian quotient projects to the full
abelianization of every actual arithmetic preimage. This keeps one geometric
inertia family throughout the original constant tower. -/
noncomputable def outerUnivGeometricToPreimageAbelianization :
    AbelianProSigmaQuotient Set.univ π.toMonoidHom.ker →ₜ*
      TopologicalAbelianization (arithmeticPreimage π G) :=
  (ContinuousMonoidHom.toContinuousMonoidHom
    (arithmeticPreimageFirstAbelianizationEquiv π G).symm).comp
      ((TopologicalAbelianization.map (outerUnivGeometricFirstPreimageMap sigma π G)).comp
        (ContinuousMonoidHom.toContinuousMonoidHom
          (abelianGeometricKernelEquiv sigma Set.univ π)))

/-- Its first-preimage class is computed by the original restricted first map. -/
theorem outerUnivGeometricToPreimageAbelianization_first
    (a : AbelianProSigmaQuotient Set.univ π.toMonoidHom.ker) :
    arithmeticPreimageFirstAbelianizationEquiv π G
        (outerUnivGeometricToPreimageAbelianization sigma π G a) =
      TopologicalAbelianization.map (outerUnivGeometricFirstPreimageMap sigma π G)
        (abelianGeometricKernelEquiv sigma Set.univ π a) :=
  (arithmeticPreimageFirstAbelianizationEquiv π G).apply_symm_apply _

/-- Original geometric representatives retain their literal values in
all arithmetic preimages, before passing to abelianization. -/
theorem outerUnivGeometricToPreimageAbelianization_apply_mk
    (d : π.toMonoidHom.ker) :
    outerUnivGeometricToPreimageAbelianization sigma π G
        (AbelianProSigmaQuotient.mk Set.univ π.toMonoidHom.ker d) =
      TopologicalAbelianization.mk (arithmeticPreimage π G)
        ⟨d.val, by
          change π d.val ∈ G
          rw [show π d.val = 1 from d.property]
          exact G.one_mem⟩ := by
  apply (arithmeticPreimageFirstAbelianizationEquiv π G).injective
  rw [outerUnivGeometricToPreimageAbelianization_first,
    abelianGeometricKernelEquiv_apply_mk, TopologicalAbelianization.map_apply_mk,
    arithmeticPreimageFirstAbelianizationEquiv_apply_mk]
  apply congrArg (TopologicalAbelianization.mk (arithmeticPreimage (arithmeticFirstProjection π) G))
  apply Subtype.ext
  exact outerUnivGeometricFirstPreimageMap_apply_mk sigma π G d

end ConstantPreimage

section CofinalPreimages

open ProCGroups.ProC

variable [IsTopologicalGroup Γ] [T2Space Γ]

/-- The actual arithmetic-preimage abelianizations of any cofinal family
jointly detect the full original geometric abelian class. The proof uses
the original first geometric kernel and needs no arithmetic section. -/
theorem outerUnivGeometric_eq_of_cofinalPreimageAbelianizations
    (hπ : Function.Surjective π) {ι : Type*} (G : ι → OpenSubgroup Γ)
    (hcofinal : ∀ U : OpenNormalSubgroup Γ, ∃ i, (G i).toSubgroup ≤ (U : Subgroup Γ))
    (a b : AbelianProSigmaQuotient Set.univ π.toMonoidHom.ker)
    (hab : ∀ i, outerUnivGeometricToPreimageAbelianization sigma π (G i) a =
      outerUnivGeometricToPreimageAbelianization sigma π (G i) b) : a = b := by
  obtain ⟨x, rfl⟩ := AbelianProSigmaQuotient.surjective_mk Set.univ π.toMonoidHom.ker a
  obtain ⟨y, rfl⟩ := AbelianProSigmaQuotient.surjective_mk Set.univ π.toMonoidHom.ker b
  let Q := ArithmeticFirstQuotient π.toMonoidHom.ker
  have : TotallyDisconnectedSpace Q :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (arithmeticFirstKernel π.toMonoidHom.ker)
      (arithmeticFirstKernel_isClosed π.toMonoidHom.ker)
  let πq : Q →ₜ* Γ := arithmeticFirstProjection π
  have hπq : Function.Surjective πq := by
    intro γ
    obtain ⟨z, hz⟩ := hπ γ
    exact ⟨arithmeticFirstMk π.toMonoidHom.ker z, hz⟩
  let H : ι → ClosedSubgroup Γ := fun i => ⟨(G i).toSubgroup, (G i).isClosed⟩
  have hfirst : arithmeticFirstGeometricMap π x = arithmeticFirstGeometricMap π y := by
    apply kernel_eq_of_cofinalPreimageAbelianizations πq hπq H hcofinal
    intro i
    have h := congrArg (arithmeticPreimageFirstAbelianizationEquiv π (G i)) (hab i)
    rw [outerUnivGeometricToPreimageAbelianization_apply_mk,
      outerUnivGeometricToPreimageAbelianization_apply_mk,
      arithmeticPreimageFirstAbelianizationEquiv_apply_mk,
      arithmeticPreimageFirstAbelianizationEquiv_apply_mk] at h
    exact h
  have habFull : TopologicalAbelianization.mk π.toMonoidHom.ker x =
      TopologicalAbelianization.mk π.toMonoidHom.ker y :=
    (arithmeticFirstGeometricEquiv π).injective hfirst
  exact congrArg (QuotientGroup.mk'
    (proCResidualCore (FiniteGroupClass.sigmaGroup Set.univ)
      (TopologicalAbelianization π.toMonoidHom.ker))) habFull

end CofinalPreimages

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
