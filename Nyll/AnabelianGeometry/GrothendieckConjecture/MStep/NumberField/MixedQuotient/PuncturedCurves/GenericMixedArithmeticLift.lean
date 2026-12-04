/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueArithmeticPathLift
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedArithmeticGeometricComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.FullOuterSchemeIsomorphism
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking

/-! # The original generic mixed arithmetic lift -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.WeightFiltration
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- An aligned geometric point identifies the generic coefficient action
with conjugation by an actual lift of the same arithmetic label. -/
theorem exists_alignedGenericMixedArithmeticLift
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K] [IsSepClosed K]
    {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k)) :
    let β := Spec.algebraMap k K
    let U := pullback β f
    let b := pullback.snd β f
    ∀ [IsIntegral U] {Ω : Type} [Field Ω] [IsSepClosed Ω]
      [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω]
      [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
      (x : Spec (.of Ω) ⟶ U), x = Scheme.genericExtensionMorphism U Ω →
      x ≫ pullback.fst β f = ξ K Ω →
    ∀ (hbase : (x ≫ b) ≫ f = ξ k Ω),
      fieldFiberExtensionIso k K Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
        ((nonempty_fiber_iso ((x ≫ b) ≫ f) (ξ k K)).some).symm →
    ∀ (σ : Gal(K/k)),
    let F := coefficientBaseChangeIso k K f σ
    ∀ (t : fiber (x ≫ F.hom) ≅ fiber x) (sigma : Set ℕ),
    let π := arithmeticFundamentalGroupHom k K f (x ≫ b)
    let P := ArithmeticQuotient sigma π.ker
    let p := arithmeticProjection sigma π
    let G := MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma
    let e := geometricMixedArithmeticKernelEquiv k K f x sigma
    let d := FullOuterEquiv.schemeIsoGroupEquiv x x F (pullbackFiberIso F.hom x ≪≫ t)
    ∃ z : P, p z = σ⁻¹ ∧ ∀ a : G,
      (e (MixedAbelianProSigma.congr sigma d a) : P) = z * (e a : P) * z⁻¹ := by
  intro β U b hU Ω hΩ hΩSep hAlg hSep hKΩ hkΩ hTower x hx hcoef hbase halign
    σ F t sigma π P p G e d
  obtain ⟨a, _, hpoint, hlabel⟩ :=
    genericCoefficient_sourceAction_of_alignedComparison k K X f Ω x hx hcoef hbase halign σ
  let S := Scheme.Spec.mapIso a.toCommRingCatIso.op
  have hS : S.hom ≫ x = x ≫ F.hom := hpoint
  have hp : S.hom ≫ (x ≫ b) = x ≫ b := by
    rw [← Category.assoc, hS, Category.assoc, coefficientBaseChangeIso_hom_snd]
  obtain ⟨z₀, hz₀, t₀, h₀⟩ :=
    exists_coefficientPath_realizes_arithmeticConjugation k K f x σ S hS hp hlabel
  obtain ⟨z, hz, hZ⟩ :=
    exists_arithmeticLift_of_coefficientPath k K f x F.hom t₀ t z₀ h₀
  have hd (v : π₁ᵉᵗ(x)) : d v = t.conjAut (fundamentalGroupHom F.hom x v) := by
    change FullOuterEquiv.schemeIsoGroupEquiv x x F (pullbackFiberIso F.hom x ≪≫ t) v = _
    rw [FullOuterEquiv.schemeIsoGroupEquiv_apply]
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  refine ⟨arithmeticMk sigma π.ker z, hz.trans hz₀, ?_⟩
  intro w
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma (π₁ᵉᵗ(x))) w
  change (e (MixedAbelianProSigma.congr sigma d (MixedAbelianProSigma.mk sigma v)) : P) =
    arithmeticMk sigma π.ker z * (e (MixedAbelianProSigma.mk sigma v) : P) *
      (arithmeticMk sigma π.ker z)⁻¹
  rw [MixedAbelianProSigma.congr_apply_mk]
  change (geometricMixedArithmeticKernelEquiv k K f x sigma
    (MixedAbelianProSigma.mk sigma (d v)) : P) =
    arithmeticMk sigma π.ker z *
      (geometricMixedArithmeticKernelEquiv k K f x sigma (MixedAbelianProSigma.mk sigma v) : P) *
      (arithmeticMk sigma π.ker z)⁻¹
  rw [geometricMixedArithmeticKernelEquiv_apply_mk, geometricMixedArithmeticKernelEquiv_apply_mk,
    hd, hZ, map_mul, map_mul, map_inv]

end AnabelianGeometry.ArithmeticIsomorphisms

namespace EtaleFundamentalGroups.Tame

/-- The selected arithmetic marking also agrees with the constant covers at
the projection of its literal geometric generic point. -/
theorem TameGenericMarking.aligned_overGeometricProjection
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K] [IsSepClosed K]
    {X : Scheme} [IsIntegral X] (f : X ⟶ Spec (.of k))
    [IsIntegral (pullback (Spec.algebraMap k K) f : Scheme)]
    (M : TameGenericMarking k K f) :
    let Ω := SeparableClosure X.functionField
    let U := pullback (Spec.algebraMap k K) f
    let b := pullback.snd (Spec.algebraMap k K) f
    let _ : Algebra k Ω := M.baseAlgebra
    let _ : Algebra K Ω := M.geometricAlgebra
    let _ : IsScalarTower k K Ω := M.coefficientTower
    let _ : Algebra U.functionField Ω := M.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    ∀ (hbase : (x ≫ b) ≫ f = ξ k Ω),
      fieldFiberExtensionIso k K Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
        ((nonempty_fiber_iso ((x ≫ b) ≫ f) (ξ k K)).some).symm := by
  intro Ω U b hbaseAlg hgeomAlg hTower hFunc x
  have h : x ≫ b = X.genericExtensionMorphism Ω := M.overOriginal
  generalize x ≫ b = z at h ⊢
  subst z
  intro hbase
  exact M.aligned

end EtaleFundamentalGroups.Tame
