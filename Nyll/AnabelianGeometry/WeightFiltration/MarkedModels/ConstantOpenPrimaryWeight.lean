module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.ConstantPrimaryCompactification
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.GeometricPrimaryConstantRestriction
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryCyclotomicWeightRestriction

/-! # The actual constant-open tower comparison for the primary weight -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open EtaleFundamentalGroups

namespace AlgebraicGeometry.FiniteEtale

universe u

private theorem pullbackCongrHom_refl {T U S : Scheme.{u}} (f : T ⟶ S) (g : U ⟶ S) :
    Limits.pullback.congrHom (f₁ := f) (g₁ := g) rfl rfl = Iso.refl (Limits.pullback f g) := by
  apply Iso.ext
  apply Limits.pullback.hom_ext
  · rw [Limits.pullback.congrHom_hom, Limits.pullback.lift_fst, Category.comp_id,
      Iso.refl_hom, Category.id_comp]
  · rw [Limits.pullback.congrHom_hom, Limits.pullback.lift_snd, Category.comp_id,
      Iso.refl_hom, Category.id_comp]

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
    [IsSepClosure k κ] [IsSepClosed κ] (E : IntermediateField k κ) [IsSepClosure E κ]
    {U : Scheme.{u}} [CompactSpace U] [QuasiSeparatedSpace U]
    (f : U ⟶ Spec (.of k))
    [CompactSpace (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f : Scheme)]
    [QuasiSeparatedSpace
      (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f : Scheme)]
    [ConnectedSpace (Limits.pullback (Spec.algebraMap k κ) f : Scheme)]
    (f' : Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f ⟶ Spec (.of E))
    (hf' : f' = Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f)
    [ConnectedSpace (Limits.pullback (Spec.algebraMap E κ) f' : Scheme)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (yE : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom E.val.toRingHom)) f')

local notation "I" => Limits.pullback.congrHom rfl hf' ≪≫ constantFieldTowerIso k κ E U f
local notation "y" => yE ≫ Iso.hom I
local notation "zE" => yE ≫ Limits.pullback.snd (Spec.map (CommRingCat.ofHom E.val.toRingHom)) f'
local notation "d" => fieldExtensionComparisonConjugator k E κ (zE ≫ f')

/-- The field comparison corrected by the original arithmetic conjugator
also applies to any equal presentation of the finite constant open. -/
theorem constantGeometricPrimaryEquiv_action_strict_of_eq
    (p : ℕ) [Fact p.Prime] (s : Gal(κ/E)) (v : AbelianProPQuotient p (π₁ᵉᵗ(yE))) :
    let A := TwoPrimeSet.primaryCongr p (pointedFundamentalGroupEquivOfIso I yE y rfl)
    let B := A.trans (geometricPrimaryGaloisAut k κ f y p d)
    B (geometricPrimaryGaloisAut E κ f' yE p s v) =
      geometricPrimaryGaloisAut k κ f y p (s.restrictScalars k) (B v) := by
  subst f'
  let ψ := Spec.map (CommRingCat.ofHom E.val.toRingHom)
  let a := Spec.map (CommRingCat.ofHom (algebraMap k E))
  let b := Spec.map (CommRingCat.ofHom (algebraMap k κ))
  let fE := Limits.pullback.fst a f
  let T := constantFieldTowerIso k κ E U f
  let δ := fieldExtensionComparisonConjugator k E κ ((yE ≫ Limits.pullback.snd ψ fE) ≫ fE)
  let P (J : Limits.pullback ψ fE ≅ Limits.pullback b f) : Prop :=
    let w := yE ≫ J.hom
    let A := TwoPrimeSet.primaryCongr p (pointedFundamentalGroupEquivOfIso J yE w rfl)
    let B := A.trans (geometricPrimaryGaloisAut k κ f w p δ)
    B (geometricPrimaryGaloisAut E κ fE yE p s v) =
      geometricPrimaryGaloisAut k κ f w p (s.restrictScalars k) (B v)
  have hT : P T := constantGeometricPrimaryEquiv_action_strict k κ E f yE p s v
  have h : Limits.pullback.congrHom rfl rfl ≪≫ T = T := by
    rw [pullbackCongrHom_refl, Iso.refl_trans]
  change P (Limits.pullback.congrHom rfl rfl ≪≫ T)
  exact h.symm ▸ hT

end AlgebraicGeometry.FiniteEtale
