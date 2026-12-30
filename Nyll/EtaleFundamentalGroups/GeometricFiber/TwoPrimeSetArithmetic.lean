/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.TwoPrimeSetFormation
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualEquivalence

/-! # The marked arithmetic quotient for the two-prime-set formation -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

open ProC FiniteGroupClass

universe u v

variable (sigma sigma' : Set ℕ)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

/-- The original residual subgroup of the geometric kernel, inside the arithmetic group. -/
def arithmeticKernel (D : Subgroup P) : Subgroup P :=
  (kernel sigma sigma' D).map D.subtype

/-- The killed geometric elements already lie in the original marked kernel. -/
theorem arithmeticKernel_le (D : Subgroup P) : arithmeticKernel sigma sigma' D ≤ D := by
  rintro _ ⟨d, _, rfl⟩
  exact d.property

variable [T2Space P]

instance arithmeticKernel_normal (D : Subgroup P) [D.Normal] [CompactSpace D] :
    (arithmeticKernel sigma sigma' D).Normal := by
  constructor
  rintro _ ⟨d, hd, rfl⟩ g
  let c : D →ₜ* D := ContinuousMonoidHom.ofClass
    (Subgroup.conjNormalContinuousMulEquiv D g)
  have hmap := map_proCResidualCore_le_of_continuousMonoidHom
    (Hereditary.of_subgroupClosed_isomClosed
      (abelianSigmaByAbelianSigma_variety sigma sigma').subgroupClosed
      (isomClosed (abelianSigmaByAbelianSigma sigma sigma'))) c
  exact ⟨c d, hmap ⟨d, hd, rfl⟩, rfl⟩

/-- The arithmetic extension retaining the original two-prime-set geometric quotient. -/
abbrev ArithmeticQuotient (D : Subgroup P) [D.Normal] [CompactSpace D] :=
  P ⧸ arithmeticKernel sigma sigma' D

/-- The original arithmetic quotient map. -/
def arithmeticMk (D : Subgroup P) [D.Normal] [CompactSpace D] :
    P →ₜ* ArithmeticQuotient sigma sigma' D :=
  ContinuousMonoidHom.quotientMk (arithmeticKernel sigma sigma' D)

/-- Every arithmetic class has a representative in the original group. -/
theorem arithmeticMk_surjective (D : Subgroup P) [D.Normal] [CompactSpace D] :
    Function.Surjective (arithmeticMk sigma sigma' D) :=
  QuotientGroup.mk'_surjective _

/-- The embedded residual subgroup is compact and hence closed. -/
theorem arithmeticKernel_isClosed (D : Subgroup P) [CompactSpace D] :
    IsClosed (arithmeticKernel sigma sigma' D : Set P) := by
  change IsClosed (D.subtype '' (kernel sigma sigma' D : Set D))
  exact ((proCResidualCore_isClosed _ _).isCompact.image
    (show Continuous (D.subtype : D → P) from continuous_subtypeVal)).isClosed

instance arithmeticQuotient_t2Space (D : Subgroup P) [D.Normal] [CompactSpace D] :
    T2Space (ArithmeticQuotient sigma sigma' D) :=
  let _ : IsClosed (arithmeticKernel sigma sigma' D : Set P) :=
    arithmeticKernel_isClosed sigma sigma' D
  inferInstance

instance arithmeticQuotient_totallyDisconnectedSpace [CompactSpace P]
    [TotallyDisconnectedSpace P] (D : Subgroup P) [D.Normal] [CompactSpace D] :
    TotallyDisconnectedSpace (ArithmeticQuotient sigma sigma' D) :=
  totallyDisconnectedSpace_quotient_closedNormal (arithmeticKernel sigma sigma' D)
    (arithmeticKernel_isClosed sigma sigma' D)

section Marked

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]

/-- The original arithmetic marking on the formation quotient. -/
def arithmeticProjection : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker →ₜ* Γ :=
  QuotientGroup.liftₜ (arithmeticKernel sigma sigma' π.toMonoidHom.ker) π
    (arithmeticKernel_le sigma sigma' _)

/-- The arithmetic marking retains the original labels on representatives. -/
@[simp] theorem arithmeticProjection_apply_mk (g : P) :
    arithmeticProjection sigma sigma' π (arithmeticMk sigma sigma' π.toMonoidHom.ker g) =
      π g := rfl

/-- The original geometric subgroup maps onto the new marked kernel. -/
def geometricKernelMap :
    π.toMonoidHom.ker →ₜ* (arithmeticProjection sigma sigma' π).toMonoidHom.ker := by
  let q := arithmeticMk sigma sigma' π.toMonoidHom.ker
  have hmem (x : π.toMonoidHom.ker) : q x.val ∈
      (arithmeticProjection sigma sigma' π).toMonoidHom.ker := x.property
  exact
    { toMonoidHom := (q.toMonoidHom.comp π.toMonoidHom.ker.subtype).codRestrict _ hmem
      continuous_toFun := (q.continuous.comp continuous_subtypeVal).subtype_mk hmem }

/-- The geometric map takes the class of the original geometric representative. -/
@[simp] theorem geometricKernelMap_coe (d : π.toMonoidHom.ker) :
    (geometricKernelMap sigma sigma' π d).val =
      arithmeticMk sigma sigma' π.toMonoidHom.ker d.val := rfl

/-- A class with trivial arithmetic label has a geometric representative. -/
theorem geometricKernelMap_surjective :
    Function.Surjective (geometricKernelMap sigma sigma' π) := by
  intro b
  obtain ⟨g, hg⟩ := arithmeticMk_surjective sigma sigma' π.toMonoidHom.ker b.val
  have hπ : π g = 1 := by
    rw [← arithmeticProjection_apply_mk sigma sigma' π g, hg]
    exact b.property
  exact ⟨⟨g, hπ⟩, Subtype.ext hg⟩

/-- Passing through the ambient quotient kills exactly the geometric residual subgroup. -/
theorem geometricKernelMap_ker :
    (geometricKernelMap sigma sigma' π).toMonoidHom.ker =
      kernel sigma sigma' π.toMonoidHom.ker := by
  ext d
  change geometricKernelMap sigma sigma' π d = 1 ↔ _
  rw [Subtype.ext_iff, geometricKernelMap_coe]
  change (d.val : P ⧸ arithmeticKernel sigma sigma' π.toMonoidHom.ker) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨t, ht, hd⟩
    exact (Subtype.ext hd : t = d) ▸ ht
  · intro hd
    exact ⟨d, hd, rfl⟩

/-- The actual geometric formation quotient identifies with the kernel of the
original marking on the arithmetic formation quotient. -/
noncomputable def geometricKernelEquiv :
    Quotient (G := π.toMonoidHom.ker) sigma sigma' ≃ₜ*
      (arithmeticProjection sigma sigma' π).toMonoidHom.ker := by
  let f := geometricKernelMap sigma sigma' π
  let K := kernel sigma sigma' π.toMonoidHom.ker
  have hker : f.toMonoidHom.ker = K := geometricKernelMap_ker sigma sigma' π
  let E := QuotientGroup.liftₜ K f hker.symm.le
  apply ContinuousMulEquiv.ofBijectiveCompactToT2 E.toMonoidHom E.continuous
  constructor
  · exact (QuotientGroup.injective_lift_iff K f.toMonoidHom hker.symm.le).mpr hker.symm
  · intro b
    obtain ⟨d, hd⟩ := geometricKernelMap_surjective sigma sigma' π b
    exact ⟨mk sigma sigma' d, hd⟩

/-- The geometric kernel equivalence is induced by the original geometric map. -/
@[simp] theorem geometricKernelEquiv_apply_mk (d : π.toMonoidHom.ker) :
    geometricKernelEquiv sigma sigma' π (mk sigma sigma' d) =
      geometricKernelMap sigma sigma' π d := rfl

/-- The original geometric quotient follows functorially from a marked arithmetic isomorphism. -/
noncomputable def geometricEquivOfMarked
    {P' : Type u} [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P'] [T2Space P']
    (π' : P' →ₜ* Γ) [CompactSpace π'.toMonoidHom.ker]
    (e : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker)
    (he : ∀ g, arithmeticProjection sigma sigma' π' (e g) =
      arithmeticProjection sigma sigma' π g) :
    Quotient (G := π.toMonoidHom.ker) sigma sigma' ≃ₜ*
      Quotient (G := π'.toMonoidHom.ker) sigma sigma' :=
  (geometricKernelEquiv sigma sigma' π).trans
    ((kernelContinuousMulEquiv e (arithmeticProjection sigma sigma' π).toMonoidHom
      (arithmeticProjection sigma sigma' π').toMonoidHom he).trans
      (geometricKernelEquiv sigma sigma' π').symm)

section Basepoint

variable {P' : Type u} [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P'] [T2Space P']
    (π' : P' →ₜ* Γ) [CompactSpace π'.toMonoidHom.ker]
    (e : P ≃ₜ* P') (he : ∀ x, π' (e x) = π x)

include he in
/-- The original residual subgroup is preserved by an isomorphism over the same arithmetic base. -/
theorem arithmeticKernel_map_eq_of_over_base :
    (arithmeticKernel sigma sigma' π.toMonoidHom.ker).map e.toMonoidHom =
      arithmeticKernel sigma sigma' π'.toMonoidHom.ker := by
  let F := kernelContinuousMulEquiv e π.toMonoidHom π'.toMonoidHom he
  let C := abelianSigmaByAbelianSigma sigma sigma'
  have hC : Hereditary C := Hereditary.of_subgroupClosed_isomClosed
    (abelianSigmaByAbelianSigma_variety sigma sigma').subgroupClosed (isomClosed C)
  have hf := map_proCResidualCore_le_of_hom hC F.toMonoidHom F.continuous_toFun
  have hb := map_proCResidualCore_le_of_hom hC F.symm.toMonoidHom F.symm.continuous_toFun
  ext x
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨F d, hf ⟨d, hd, rfl⟩, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    refine ⟨(F.symm d).val, ⟨F.symm d, hb ⟨d, hd, rfl⟩, rfl⟩, ?_⟩
    exact congrArg Subtype.val (F.apply_symm_apply d)

/-- An original arithmetic isomorphism over the same marked base induces the
corresponding isomorphism of two-prime-set formation quotients. -/
noncomputable def arithmeticCongr :
    ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker :=
  QuotientGroup.congrₜ _ _ e (arithmeticKernel_map_eq_of_over_base sigma sigma' π π' e he)

/-- The actual arithmetic isomorphism descends on original representatives. -/
@[simp] theorem arithmeticCongr_apply_mk (g : P) :
    arithmeticCongr sigma sigma' π π' e he (arithmeticMk sigma sigma' π.toMonoidHom.ker g) =
      arithmeticMk sigma sigma' π'.toMonoidHom.ker (e g) := rfl

include he in
/-- The descended isomorphism preserves the original arithmetic marking. -/
theorem arithmeticCongr_over_base (g : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker) :
    arithmeticProjection sigma sigma' π' (arithmeticCongr sigma sigma' π π' e he g) =
      arithmeticProjection sigma sigma' π g := by
  obtain ⟨x, rfl⟩ := arithmeticMk_surjective sigma sigma' π.toMonoidHom.ker g
  exact he x

end Basepoint

end Marked

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
