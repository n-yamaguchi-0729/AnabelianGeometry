/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverGeometricKernel
public import Nyll.ProCGroups.Abelian.ArithmeticRestrictionQuotients
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Original arithmetic quotients of actual finite constant covers

The full first and Sigma mixed quotients of the actual constant cover are
identified with the original quotient's arithmetic inverse image. Both maps
retain the original pointed inclusion and the specified finite-field labels.
Their projection square retains the entire first geometric abelian layer.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u

/-- The original compact kernel stays compact inside its arithmetic inverse image. -/
theorem restrictedKernelCompact
    {P Γ : Type*} [Group P] [Group Γ] [TopologicalSpace P] [TopologicalSpace Γ]
    [IsTopologicalGroup P] (π : P →ₜ* Γ) [CompactSpace (π).toMonoidHom.ker]
    (G : OpenSubgroup Γ) :
    CompactSpace ((π).toMonoidHom.ker.subgroupOf (arithmeticPreimage π G).toSubgroup) := by
  have hle : (π).toMonoidHom.ker ≤ (arithmeticPreimage π G).toSubgroup := by
    intro x hx
    change π x ∈ G
    rw [show π x = 1 from hx]
    exact G.one_mem
  exact (Subgroup.subgroupOfContinuousMulEquivOfLe hle).symm.toHomeomorph.compactSpace

attribute [local instance] restrictedKernelCompact

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme.{u}} [ConnectedSpace X] (f : X ⟶ Spec (.of k))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (e : G ≃ₜ* Gal(κ/E))
  (he : ∀ (σ : G) (x : κ), e σ x = (σ : Gal(κ/k)) x)

local notation "π" => arithmeticFundamentalGroupHom k κ f xi
local notation "pE" => arithmeticConstantFieldLift k E κ f xi
local notation "πE" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) pE
local notation "H" => arithmeticPreimage π G

omit [Finite k] [IsSepClosure k κ] [IsSepClosure E κ] in
/-- The actual constant-cover group carries the topology transported by its pointed inclusion. -/
theorem constantCoverTopologicalGroup : IsTopologicalGroup π₁ᵉᵗ(pE) := by
  let α := pointedCoverGroupEquivStabilizer
    ((pullback f).obj (originalConstantFieldCover k E)) pE xi
    (arithmeticConstantFieldLift_comp k E κ f xi)
  exact Topology.IsInducing.isTopologicalGroup α α.toHomeomorph.isInducing

attribute [local instance] constantCoverTopologicalGroup

/-- The full first quotient of the actual constant cover is the original
first quotient's arithmetic inverse image, using the original pointed map. -/
def constantCoverFirstQuotientEquiv :
    ArithmeticFirstQuotient (πE).toMonoidHom.ker ≃ₜ*
      arithmeticPreimage (arithmeticFirstProjection π) G := by
  letI htop : IsTopologicalGroup π₁ᵉᵗ(pE) := constantCoverTopologicalGroup k κ E f xi
  letI hcompact : CompactSpace (πE).toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker πE
  letI hnormal : (πE).toMonoidHom.ker.Normal := MonoidHom.normal_ker (πE).toMonoidHom
  letI hnormalH : ((π).toMonoidHom.ker.subgroupOf (H).toSubgroup).Normal :=
    (MonoidHom.normal_ker (π).toMonoidHom).subgroupOf (H).toSubgroup
  let hnormalFirst : (arithmeticFirstKernel (πE).toMonoidHom.ker).Normal :=
    @arithmeticFirstKernel_normal π₁ᵉᵗ(pE) inferInstance inferInstance htop
      (πE).toMonoidHom.ker hnormal
  letI gFirst : Group (ArithmeticFirstQuotient (πE).toMonoidHom.ker) :=
    @QuotientGroup.Quotient.group π₁ᵉᵗ(pE) inferInstance
      (arithmeticFirstKernel (πE).toMonoidHom.ker) hnormalFirst
  let eFirst : ArithmeticFirstQuotient (πE).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient ((π).toMonoidHom.ker.subgroupOf (H).toSubgroup) :=
    @arithmeticFirstCongr π₁ᵉᵗ(pE) inferInstance inferInstance htop
    (πE).toMonoidHom.ker hcompact hnormal inferInstance
    H inferInstance inferInstance (arithmeticPreimage_isTopologicalGroup π G) inferInstance
    ((π).toMonoidHom.ker.subgroupOf (H).toSubgroup) hnormalH
    (constantCoverGroupEquivArithmeticPreimage k κ E f xi G hfix)
    (constantCoverGroupEquivArithmeticPreimage_geometricKernel k κ E f xi G hfix e he)
  exact @ContinuousMulEquiv.trans
    (ArithmeticFirstQuotient (πE).toMonoidHom.ker)
    (ArithmeticFirstQuotient ((π).toMonoidHom.ker.subgroupOf (H).toSubgroup))
    inferInstance inferInstance gFirst.toMul inferInstance
    (arithmeticPreimage (arithmeticFirstProjection π) G) inferInstance inferInstance
    eFirst (arithmeticFirstRestrictionEquiv π G)

/-- Evaluation on an actual covering-group element retains its original
pointed inclusion in the base arithmetic group. -/
@[simp] theorem constantCoverFirstQuotientEquiv_apply_mk (γ : π₁ᵉᵗ(pE)) :
    (constantCoverFirstQuotientEquiv k κ E f xi G hfix e he
        (arithmeticFirstMk (πE).toMonoidHom.ker γ) :
      ArithmeticFirstQuotient (π).toMonoidHom.ker) =
      arithmeticFirstMk (π).toMonoidHom.ker (pointedFundamentalGroupHom
        ((pullback f).obj (originalConstantFieldCover k E)).hom pE xi
        (arithmeticConstantFieldLift_comp k E κ f xi) γ) := by
  change arithmeticFirstMk (π).toMonoidHom.ker
      (constantCoverGroupEquivArithmeticPreimage k κ E f xi G hfix γ : π₁ᵉᵗ(xi)) = _
  exact congrArg (arithmeticFirstMk (π).toMonoidHom.ker)
    (constantCoverGroupEquivArithmeticPreimage_coe k κ E f xi G hfix γ)

/-- The first quotient equivalence preserves the cover's original arithmetic
map over the specified finite extension. -/
theorem constantCoverFirstQuotientEquiv_arithmetic
    (x : ArithmeticFirstQuotient (πE).toMonoidHom.ker) :
    reparametrizedArithmetic (arithmeticFirstProjection π) G e
        (constantCoverFirstQuotientEquiv k κ E f xi G hfix e he x) =
      arithmeticFirstProjection πE x := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticFirstKernel (πE).toMonoidHom.ker) x
  exact constantCoverGroupEquivArithmeticPreimage_arithmetic k κ E f xi G hfix e he γ

variable (sigma : Set ℕ)

/-- The actual constant cover's Sigma mixed quotient is the original Sigma
quotient's arithmetic inverse image, with unchanged geometric first layer. -/
def constantCoverMixedQuotientEquiv :
    ArithmeticQuotient sigma (πE).toMonoidHom.ker ≃ₜ*
      arithmeticPreimage (arithmeticProjection sigma π) G := by
  letI htop : IsTopologicalGroup π₁ᵉᵗ(pE) := constantCoverTopologicalGroup k κ E f xi
  letI hcompact : CompactSpace (πE).toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker πE
  letI hnormal : (πE).toMonoidHom.ker.Normal := MonoidHom.normal_ker (πE).toMonoidHom
  letI hnormalH : ((π).toMonoidHom.ker.subgroupOf (H).toSubgroup).Normal :=
    (MonoidHom.normal_ker (π).toMonoidHom).subgroupOf (H).toSubgroup
  let hnormalMixed : (arithmeticKernel sigma (πE).toMonoidHom.ker).Normal :=
    @arithmeticKernel_normal sigma π₁ᵉᵗ(pE) inferInstance inferInstance htop
      (πE).toMonoidHom.ker hnormal hcompact
  letI gMixed : Group (ArithmeticQuotient sigma (πE).toMonoidHom.ker) :=
    @QuotientGroup.Quotient.group π₁ᵉᵗ(pE) inferInstance
      (arithmeticKernel sigma (πE).toMonoidHom.ker) hnormalMixed
  let eMixed : ArithmeticQuotient sigma (πE).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma ((π).toMonoidHom.ker.subgroupOf (H).toSubgroup) :=
    @arithmeticCongr π₁ᵉᵗ(pE) H inferInstance inferInstance htop
    inferInstance inferInstance (arithmeticPreimage_isTopologicalGroup π G)
    sigma (πE).toMonoidHom.ker ((π).toMonoidHom.ker.subgroupOf (H).toSubgroup)
    hcompact (restrictedKernelCompact π G)
    (constantCoverGroupEquivArithmeticPreimage k κ E f xi G hfix)
    (constantCoverGroupEquivArithmeticPreimage_geometricKernel k κ E f xi G hfix e he)
    hnormal hnormalH
  exact @ContinuousMulEquiv.trans
    (ArithmeticQuotient sigma (πE).toMonoidHom.ker)
    (ArithmeticQuotient sigma ((π).toMonoidHom.ker.subgroupOf (H).toSubgroup))
    inferInstance inferInstance gMixed.toMul inferInstance
    (arithmeticPreimage (arithmeticProjection sigma π) G) inferInstance inferInstance
    eMixed (arithmeticRestrictionEquiv π G sigma)

/-- The Sigma comparison retains the original covering representative. -/
@[simp] theorem constantCoverMixedQuotientEquiv_apply_mk (γ : π₁ᵉᵗ(pE)) :
    (constantCoverMixedQuotientEquiv k κ E f xi G hfix e he sigma
        (arithmeticMk sigma (πE).toMonoidHom.ker γ) :
      ArithmeticQuotient sigma (π).toMonoidHom.ker) =
      arithmeticMk sigma (π).toMonoidHom.ker (pointedFundamentalGroupHom
        ((pullback f).obj (originalConstantFieldCover k E)).hom pE xi
        (arithmeticConstantFieldLift_comp k E κ f xi) γ) := by
  change arithmeticMk sigma (π).toMonoidHom.ker
      (constantCoverGroupEquivArithmeticPreimage k κ E f xi G hfix γ : π₁ᵉᵗ(xi)) = _
  exact congrArg (arithmeticMk sigma (π).toMonoidHom.ker)
    (constantCoverGroupEquivArithmeticPreimage_coe k κ E f xi G hfix γ)

/-- The Sigma quotient comparison preserves the original finite-extension
arithmetic marking, with the same constant restriction equivalence. -/
theorem constantCoverMixedQuotientEquiv_arithmetic
    (x : ArithmeticQuotient sigma (πE).toMonoidHom.ker) :
    reparametrizedArithmetic (arithmeticProjection sigma π) G e
        (constantCoverMixedQuotientEquiv k κ E f xi G hfix e he sigma x) =
      arithmeticProjection sigma πE x := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticKernel sigma (πE).toMonoidHom.ker) x
  exact constantCoverGroupEquivArithmeticPreimage_arithmetic k κ E f xi G hfix e he γ

/-- Both canonical constant-cover identifications retain the same projection
to the entire first geometric abelian quotient. -/
theorem constantCoverMixedQuotientEquiv_firstProjection
    (x : ArithmeticQuotient sigma (πE).toMonoidHom.ker) :
    (constantCoverFirstQuotientEquiv k κ E f xi G hfix e he
        (firstProjection (πE).toMonoidHom.ker sigma x) :
      ArithmeticFirstQuotient (π).toMonoidHom.ker) =
      firstProjection (π).toMonoidHom.ker sigma
        (constantCoverMixedQuotientEquiv k κ E f xi G hfix e he sigma x) := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticKernel sigma (πE).toMonoidHom.ker) x
  exact (constantCoverFirstQuotientEquiv_apply_mk k κ E f xi G hfix e he γ).trans
    (congrArg (firstProjection (π).toMonoidHom.ker sigma)
      (constantCoverMixedQuotientEquiv_apply_mk k κ E f xi G hfix e he sigma γ)).symm

end AnabelianGeometry.FiniteField.ArithmeticSection
