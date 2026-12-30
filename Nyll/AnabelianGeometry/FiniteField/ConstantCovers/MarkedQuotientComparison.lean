/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.FirstQuotientComparison
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison

/-! # Marked comparisons of nested tame and abelian quotients -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection
open AnabelianGeometry.ArithmeticIsomorphisms

namespace EtaleFundamentalGroups.Tame

universe u

section MarkedNativeConstantCovers

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension

open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

attribute [local instance] constantCoverTameGeometricKernel_compactSpace

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X₁ U₁ X₂ U₂ : Scheme.{u}}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsLocallyNoetherian U₁] [QuasiSeparatedSpace U₁]
  [IsIntegral X₂] [IsNormalIntegral X₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  [IsLocallyNoetherian U₂] [QuasiSeparatedSpace U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₁] [IsProper c₁]
  [GeometricallyConnected c₁]
  (c₂ : X₂ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₂] [IsProper c₂]
  [GeometricallyConnected c₂]
  (j₁ : U₁ ⟶ X₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : U₂ ⟶ X₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]
  (Ω₁ Ω₂ : Type u) [Field Ω₁] [Field Ω₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]
  (sigma : Set ℕ)

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ (U₁.genericExtensionMorphism Ω₁)

local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ (U₂.genericExtensionMorphism Ω₂)

local notation "cE₁" => constantBaseChangeCompactificationStructure k E c₁

local notation "cE₂" => constantBaseChangeCompactificationStructure k E c₂

local notation "jE₁" => constantBaseChangeOpen k E c₁ j₁

local notation "jE₂" => constantBaseChangeOpen k E c₂ j₂

local notation "xE₁" => arithmeticConstantFieldLift k E κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)

local notation "xE₂" => arithmeticConstantFieldLift k E κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)

local notation "TE₁" => π₁ᵗ(cE₁, jE₁, xE₁)

local notation "TE₂" => π₁ᵗ(cE₂, jE₂, xE₂)

local notation "πE₁" => tameArithmeticProjection E κ cE₁ jE₁ xE₁

local notation "πE₂" => tameArithmeticProjection E κ cE₂ jE₂ xE₂

local notation "GE" =>
  AnabelianGeometry.ArithmeticIsomorphisms.nativeConstantCoverFixingGroup k κ E

local notation "IE₁" => constantCoverTameEquivArithmeticPreimage k κ E c₁ j₁ Ω₁

local notation "IE₂" => constantCoverTameEquivArithmeticPreimage k κ E c₂ j₂ Ω₂

local notation "BE₁" => TopologicalAbelianization.congr IE₁

local notation "BE₂" => TopologicalAbelianization.congr IE₂

local notation "FE₁" => constantCoverTameFirstQuotientEquiv k κ E c₁ j₁ Ω₁

local notation "FE₂" => constantCoverTameFirstQuotientEquiv k κ E c₂ j₂ Ω₂

local notation "ME₁" => constantCoverTameMixedQuotientEquiv k κ E c₁ j₁ Ω₁ sigma

local notation "ME₂" => constantCoverTameMixedQuotientEquiv k κ E c₂ j₂ Ω₂ sigma

variable
  (Φ : ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₁ j₁ (Scheme.genericExtensionMorphism U₁ Ω₁)).toMonoidHom.ker
    ≃ₜ* ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₂ j₂ (Scheme.genericExtensionMorphism U₂ Ω₂)).toMonoidHom.ker)

variable
  (hΦ :
    let t₁ := tameArithmeticProjection k κ c₁ j₁ (Scheme.genericExtensionMorphism U₁ Ω₁)
    let t₂ := tameArithmeticProjection k κ c₂ j₂ (Scheme.genericExtensionMorphism U₂ Ω₂)
    let Q₁ := ArithmeticQuotient sigma t₁.toMonoidHom.ker
    let Q₂ := ArithmeticQuotient sigma t₂.toMonoidHom.ker
    let p₁ : Q₁ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₁
    let p₂ : Q₂ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₂
    let e : Q₁ ≃* Q₂ := ContinuousMulEquiv.toMulEquiv Φ
    ∀ z : Q₁, p₂.toMonoidHom.toFun (e.toFun z) = p₁.toMonoidHom.toFun z)

local notation "RM" => arithmeticPreimageEquiv Φ hΦ GE

local notation "RF" => arithmeticPreimageEquiv (firstEquivOfMarked sigma π₁ π₂ Φ hΦ)
  (firstEquivOfMarked_over_base sigma π₁ π₂ Φ hΦ) GE

local notation "RE" => arithmeticPreimageAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ GE

/-- The same original marked mixed map on the actual two native constant covers. -/
noncomputable def constantCoverMarkedTameEquiv :
    ArithmeticQuotient sigma (πE₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (πE₂).toMonoidHom.ker :=
  (ME₁).trans ((RM).trans (ME₂).symm)

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
private theorem constantCoverMarkedTameEquiv_mixed_value
    (z : ArithmeticQuotient sigma (πE₁).toMonoidHom.ker) :
    let y := constantCoverMarkedTameEquiv k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ z
    (ME₂) y = (RM) ((ME₁) z) :=
  (ME₂).apply_symm_apply _

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The induced native constant-cover map preserves the original relative marking. -/
theorem constantCoverMarkedTameEquiv_over_base
    (z : ArithmeticQuotient sigma (πE₁).toMonoidHom.ker) :
    arithmeticProjection sigma πE₂
        (constantCoverMarkedTameEquiv k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ z) =
      arithmeticProjection sigma πE₁ z := by
  let y := constantCoverMarkedTameEquiv k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ z
  let a := KummerTheory.fixingSubgroupContinuousEquiv E
  have hxy := constantCoverMarkedTameEquiv_mixed_value k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ z
  exact (constantCoverTameMixedQuotientEquiv_arithmetic
    k κ E c₂ j₂ Ω₂ sigma y).symm.trans
    ((congrArg (reparametrizedArithmetic (arithmeticProjection sigma π₂) GE a) hxy).trans
      ((arithmeticPreimageEquiv_reparametrizedArithmetic Φ hΦ GE a (ME₁ z)).trans
        (constantCoverTameMixedQuotientEquiv_arithmetic k κ E c₁ j₁ Ω₁ sigma z)))

local notation "ΦE" => constantCoverMarkedTameEquiv k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ

local notation "hΦE" =>
  constantCoverMarkedTameEquiv_over_base k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The first map of the actual constant cover is the restriction of the same
original first map, as an equality in the original arithmetic preimage. -/
theorem constantCoverMarkedTameEquiv_first
    (q : ArithmeticFirstQuotient (πE₁).toMonoidHom.ker) :
    FE₂ (firstEquivOfMarked sigma πE₁ πE₂ ΦE hΦE q) = RF (FE₁ q) := by
  obtain ⟨z, rfl⟩ := firstProjection_surjective (πE₁).toMonoidHom.ker sigma q
  apply Subtype.ext
  rw [firstEquivOfMarked_firstProjection,
    constantCoverTameMixedQuotientEquiv_firstProjection]
  let z₁ := ME₁ z
  let p₂ := firstProjection (π₂).toMonoidHom.ker sigma
  let f := firstEquivOfMarked sigma π₁ π₂ Φ hΦ
  have hxy := constantCoverMarkedTameEquiv_mixed_value k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ z
  have hmap := congrArg (fun v => p₂ v.val) hxy
  have hf := firstEquivOfMarked_firstProjection sigma π₁ π₂ Φ hΦ z₁.val
  have h₁ := constantCoverTameMixedQuotientEquiv_firstProjection k κ E c₁ j₁ Ω₁ sigma z
  have hRF := arithmeticPreimageEquiv_coe f (firstEquivOfMarked_over_base sigma π₁ π₂ Φ hΦ)
    GE (FE₁ (firstProjection (πE₁).toMonoidHom.ker sigma z))
  exact hmap.trans (hf.symm.trans ((congrArg f h₁.symm).trans hRF.symm))

/-- The full abelian map of the actual marked constant-cover mixed
isomorphism. It uses the original public abelianization construction directly. -/
noncomputable def constantCoverAbelianEquivOfMarked :
    TopologicalAbelianization TE₁ ≃ₜ* TopologicalAbelianization TE₂ :=
  originalAbelianEquivOfMarked sigma πE₁ πE₂ ΦE hΦE

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The actual constant-stage abelian map has the original preimage
formula. This connects its direct marked-map definition to native transfer. -/
theorem constantCoverAbelianEquivOfMarked_preimage (z : TopologicalAbelianization TE₁) :
    BE₂ (constantCoverAbelianEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ z) =
      RE (BE₁ z) := by
  obtain ⟨a, rfl⟩ := TopologicalAbelianization.surjective_mk TE₁ z
  let F₁ := arithmeticPreimageFirstAbelianizationEquiv π₁ GE
  let F₂ := arithmeticPreimageFirstAbelianizationEquiv π₂ GE
  let L := TopologicalAbelianization.congr RF
  apply F₂.injective
  let q := arithmeticFirstMk (πE₁).toMonoidHom.ker a
  let r := firstEquivOfMarked sigma πE₁ πE₂ ΦE hΦE q
  let m₂ := TopologicalAbelianization.mk (arithmeticPreimage (arithmeticFirstProjection π₂) GE)
  have ha := originalAbelianEquivOfMarked_apply_mk sigma πE₁ πE₂ ΦE hΦE a
  have hleft := constantCoverTameFirstQuotientEquiv_toAbelianization k κ E c₂ j₂ Ω₂ r
  have hmk := arithmeticFirstToAbelianization_apply_mk (πE₁).toMonoidHom.ker a
  have hsource := constantCoverTameFirstQuotientEquiv_toAbelianization k κ E c₁ j₁ Ω₁ q
  have hf := constantCoverMarkedTameEquiv_first k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ q
  have hright := arithmeticPreimageAbelianEquivOfMarked_first
    sigma π₁ π₂ Φ hΦ GE (BE₁ (TopologicalAbelianization.mk TE₁ a))
  calc
    _ = m₂ (FE₂ r) := (congrArg (fun v => F₂ (BE₂ v)) ha).trans hleft
    _ = m₂ (RF (FE₁ q)) := congrArg m₂ hf
    _ = L (F₁ (BE₁ (TopologicalAbelianization.mk TE₁ a))) :=
      (TopologicalAbelianization.congr_apply_mk RF (FE₁ q)).symm.trans
        (congrArg L (hsource.symm.trans (congrArg (fun v => F₁ (BE₁ v)) hmk)))
    _ = _ := hright.symm

end MarkedNativeConstantCovers

end EtaleFundamentalGroups.Tame
