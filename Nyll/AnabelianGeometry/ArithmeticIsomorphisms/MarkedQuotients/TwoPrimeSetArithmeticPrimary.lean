module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.TameAbelianProPComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.TwoPrimeSetArithmetic
public import Nyll.ProCGroups.FiniteGroups.PrimeSigma
public import Nyll.ProCGroups.FiniteGroups.SigmaMonotonicity

/-! # The original primary geometric abelianization and its arithmetic action -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC
open scoped IsMulCommutative

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

open FiniteGroupClass

universe u v

variable (sigma sigma' : Set ℕ) (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma')

local instance arithmeticPrimary_markedKernel_compactSpace
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] (π : P →ₜ* Γ)
    [CompactSpace π.toMonoidHom.ker] :
    CompactSpace (arithmeticProjection sigma sigma' π).toMonoidHom.ker :=
  Function.Surjective.compactSpace
    (geometricKernelMap sigma sigma' π).continuous_toFun
    (geometricKernelMap_surjective sigma sigma' π)

section Primary

/-- The mixed geometric quotient retains the maximal abelian pro-p quotient
for each prime in the outer set. -/
theorem mixedKernel_le_primaryKernel (hp : p ∈ sigma')
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    kernel sigma sigma' G ≤ AbelianProPQuotient.kernel p G := by
  let C := abelianSigmaByAbelianSigma sigma sigma'
  let A := AbelianProPQuotient p G
  have hA : HasOpenNormalBasisInClass (pGroup p) A :=
    AbelianProPQuotient.hasOpenNormalBasisInClass p G
  have hC : HasOpenNormalBasisInClass C A := by
    apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
    intro U
    have hP := hA.quotient_mem (pGroup_formation p) U
    have hSigma : sigmaGroup sigma' (A ⧸ (U : Subgroup A)) :=
      sigmaGroup_mono (Set.singleton_subset_iff.mpr hp)
        ((sigmaGroup_singleton_iff_pGroup p _).mpr hP)
    let q := QuotientGroup.mk' (U : Subgroup A)
    let : IsMulCommutative (A ⧸ (U : Subgroup A)) :=
      IsMulCommutative.of_comm (fun x y => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (U : Subgroup A) x
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (U : Subgroup A) y
        change q x * q y = q y * q x
        rw [← map_mul, ← map_mul, mul_comm x y])
    exact abelianSigmaByAbelianSigma_of_commutative sigma sigma' hSigma
  exact proCResidualCore_le_ker_of_continuousMonoidHom_to_proC
    (Hereditary.of_subgroupClosed_isomClosed
      (abelianSigmaByAbelianSigma_variety sigma sigma').subgroupClosed (isomClosed C))
    (AbelianProPQuotient.mk p G) hC

/-- A continuous group isomorphism induces the corresponding primary abelian isomorphism. -/
def primaryCongr
    {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G] [T2Space G] [T2Space H]
    [TotallyDisconnectedSpace G] (e : G ≃ₜ* H) :
    AbelianProPQuotient p G ≃ₜ* AbelianProPQuotient p H := by
  let f := ContinuousMonoidHom.toContinuousMonoidHom e
  apply AbelianProPQuotient.equivOfSurjectiveKernelLe p f e.surjective
  rw [(MonoidHom.ker_eq_bot_iff f.toMonoidHom).mpr e.injective]
  exact bot_le

/-- The induced primary isomorphism maps the original representatives. -/
theorem primaryCongr_apply_mk
    {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G] [T2Space G] [T2Space H]
    [TotallyDisconnectedSpace G] (e : G ≃ₜ* H) (g : G) :
    primaryCongr p e (AbelianProPQuotient.mk p G g) = AbelianProPQuotient.mk p H (e g) :=
  rfl

/-- Conjugation by an original ambient representative on the primary abelian geometric group. -/
def primaryConjugation {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (D : Subgroup P) [D.Normal] [CompactSpace D] (g : P) :
    AbelianProPQuotient p D →ₜ* AbelianProPQuotient p D :=
  AbelianProPQuotient.map p (ContinuousMonoidHom.toContinuousMonoidHom
    (Subgroup.conjNormalContinuousMulEquiv D g))

/-- Conjugation is computed by conjugating the original representative and applying the quotient. -/
@[simp] theorem primaryConjugation_apply_mk
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (D : Subgroup P) [D.Normal] [CompactSpace D] (g : P) (d : D) :
    primaryConjugation p D g (AbelianProPQuotient.mk p D d) =
      AbelianProPQuotient.mk p D (Subgroup.conjNormalContinuousMulEquiv D g d) := rfl

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]

local notation "D" => π.toMonoidHom.ker
local notation "E" =>
  MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (arithmeticProjection sigma sigma' π))
local notation "q" => arithmeticMk sigma sigma' D

include hp in
/-- The primary first geometric layer is retained inside the original arithmetic quotient. -/
def primaryGeometricKernelEquiv [TotallyDisconnectedSpace P] :
    AbelianProPQuotient p D ≃ₜ* AbelianProPQuotient p E :=
  AbelianProPQuotient.equivOfSurjectiveKernelLe p (geometricKernelMap sigma sigma' π)
    (geometricKernelMap_surjective sigma sigma' π)
    ((geometricKernelMap_ker sigma sigma' π).trans_le
      (mixedKernel_le_primaryKernel sigma sigma' p hp D))

/-- The primary comparison is induced by the original arithmetic quotient on representatives. -/
@[simp] theorem primaryGeometricKernelEquiv_apply_mk [TotallyDisconnectedSpace P] (d : D) :
    primaryGeometricKernelEquiv sigma sigma' p hp π (AbelianProPQuotient.mk p D d) =
      AbelianProPQuotient.mk p E (geometricKernelMap sigma sigma' π d) :=
  rfl

/-- The primary comparison intertwines both original ambient conjugations. -/
theorem primaryGeometricKernelEquiv_conjugation [TotallyDisconnectedSpace P]
    (g : P) (a : AbelianProPQuotient p D) :
    primaryGeometricKernelEquiv sigma sigma' p hp π (primaryConjugation p D g a) =
      primaryConjugation p E (q g) (primaryGeometricKernelEquiv sigma sigma' p hp π a) := by
  obtain ⟨d, rfl⟩ := AbelianProPQuotient.surjective_mk p D a
  simp only [primaryConjugation_apply_mk, primaryGeometricKernelEquiv_apply_mk]
  apply congrArg (AbelianProPQuotient.mk p E)
  apply Subtype.ext
  change q (g * d.val * g⁻¹) = q g * q d.val * (q g)⁻¹
  rw [map_mul, map_mul, map_inv]

end Primary

section Marked

variable {P P' : Type u} [Group P] [Group P'] [TopologicalSpace P] [TopologicalSpace P']
    [IsTopologicalGroup P] [IsTopologicalGroup P'] [CompactSpace P] [CompactSpace P']
    [T2Space P] [T2Space P'] [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace P']
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
    [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]

local notation "D" => π.toMonoidHom.ker
local notation "D'" => π'.toMonoidHom.ker
local notation "E" =>
  MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (arithmeticProjection sigma sigma' π))
local notation "E'" =>
  MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (arithmeticProjection sigma sigma' π'))
local notation "q" => arithmeticMk sigma sigma' D
local notation "q'" => arithmeticMk sigma sigma' D'

variable (e : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker)
    (he : ∀ g, arithmeticProjection sigma sigma' π' (e g) =
      arithmeticProjection sigma sigma' π g)

local notation "F" => kernelContinuousMulEquiv e
  (ContinuousMonoidHom.toMonoidHom (arithmeticProjection sigma sigma' π))
  (ContinuousMonoidHom.toMonoidHom (arithmeticProjection sigma sigma' π')) he

omit [CompactSpace P'] [TotallyDisconnectedSpace P'] in
include he in
private theorem markedPrimaryCongr_conjugation
    (b : ArithmeticQuotient sigma sigma' D) (a : AbelianProPQuotient p E) :
    primaryCongr p F (primaryConjugation p E b a) =
      primaryConjugation p E' (e b) (primaryCongr p F a) := by
  obtain ⟨d, rfl⟩ := AbelianProPQuotient.surjective_mk p E a
  simp only [primaryConjugation_apply_mk, primaryCongr_apply_mk]
  apply congrArg (AbelianProPQuotient.mk p E')
  apply Subtype.ext
  change e (b * d.val * b⁻¹) = e b * e d.val * (e b)⁻¹
  rw [map_mul, map_mul, map_inv]

include hp he in
/-- The original marked mixed isomorphism induces the primary first geometric isomorphism. -/
def primaryGeometricEquivOfMarked :
    AbelianProPQuotient p D ≃ₜ* AbelianProPQuotient p D' :=
  (primaryGeometricKernelEquiv sigma sigma' p hp π).trans
    ((primaryCongr p F).trans (primaryGeometricKernelEquiv sigma sigma' p hp π').symm)

omit [CompactSpace P'] in
include hp he in
/-- The primary first-layer comparison intertwines conjugation by corresponding lifts
in the original arithmetic groups. -/
theorem primaryGeometricEquivOfMarked_conjugation
    (g : P) (g' : P') (hg : e (q g) = q' g') (a : AbelianProPQuotient p D) :
    primaryGeometricEquivOfMarked sigma sigma' p hp π π' e he (primaryConjugation p D g a) =
      primaryConjugation p D' g' (primaryGeometricEquivOfMarked sigma sigma' p hp π π' e he a) := by
  apply (primaryGeometricKernelEquiv sigma sigma' p hp π').injective
  simp only [primaryGeometricEquivOfMarked, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.apply_symm_apply, primaryGeometricKernelEquiv_conjugation,
    markedPrimaryCongr_conjugation, hg]

end Marked

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
