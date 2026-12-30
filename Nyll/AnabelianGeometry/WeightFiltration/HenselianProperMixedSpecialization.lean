/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

public import Nyll.SchemeTheory.FiniteEtale.ClopenFull
public import Nyll.AnabelianGeometry.WeightFiltration.ProperMixedSpecializationAtClosed
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationCriterionFibreTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.DVRCompletionComparison
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral

/-! # The proper mixed specialization on the original DVR fibres -/

@[expose] public section

noncomputable section

attribute [local instance] AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale IsLocalRing
open EtaleFundamentalGroups.StrictHenselian
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

private theorem finiteEtale_pullback_symmetry_comp_isEquivalence
    {F S T Y : Scheme.{u}} (f : F ⟶ S) (s : T ⟶ S)
    (q : pullback s f ⟶ Y) [(FiniteEtale.pullback q).IsEquivalence] :
    (FiniteEtale.pullback ((pullbackSymmetry f s).hom ≫ q)).IsEquivalence := by
  let e := pullbackSymmetry f s
  let : (FiniteEtale.pullback e.hom).IsEquivalence := by
    unfold AlgebraicGeometry.FiniteEtale.pullback
    infer_instance
  let comparison : FiniteEtale.pullback (e.hom ≫ q) ≅
      FiniteEtale.pullback q ⋙ FiniteEtale.pullback e.hom :=
    MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤) e.hom q
  exact Functor.isEquivalence_of_iso comparison.symm

private theorem exists_algebraicallyClosedPoint (S : Scheme.{u}) [Nonempty S] :
    ∃ (E : Type u) (_ : Field E) (_ : IsAlgClosed E),
      Nonempty (Spec (.of E) ⟶ S) := by
  let x := Classical.choice (inferInstance : Nonempty S)
  let E := AlgebraicClosure (S.residueField x)
  exact ⟨E, inferInstance, inferInstance,
    ⟨Spec.algebraMap (S.residueField x) E ≫ S.fromSpecResidueField x⟩⟩

/-- The completed specialization transports to the literal geometric
generic and closed fibres of the original DVR family. The chosen path
and projection triangle are on the original total space. The residue
comparison is the canonical isomorphism of the actual completion. -/
theorem exists_dvrProperMixedSpecialization_finiteCriterion
    (D : Type u) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [IsSepClosed (ResidueField D)]
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Smooth f] [GeometricallyConnected f]
    (p : Spec (.of D) ⟶ S)
    {K k : Type u} [Field K] [IsSepClosed K] [Field k] [IsSepClosed k]
    (η : FractionRing D →+* K) (o : ResidueField D →+* k)
    (c : ℕ) [CharP (ResidueField D) c] (sigma : Set ℕ) (hc : c = 0 ∨ c ∉ sigma) :
    let g := pullback.fst p f
    let γ := Spec.map (CommRingCat.ofHom η) ≫ Spec.algebraMap D (FractionRing D)
    let δ := Spec.map (CommRingCat.ofHom (o.comp (residue D)))
    let pη := pullback.snd γ g ≫ pullback.snd p f
    let ps := pullback.snd δ g ≫ pullback.snd p f
    ∃ (Ωη : Type u) (_ : Field Ωη) (_ : IsAlgClosed Ωη)
      (Ωs : Type u) (_ : Field Ωs) (_ : IsAlgClosed Ωs)
      (xη : Spec (.of Ωη) ⟶ pullback γ g) (xs : Spec (.of Ωs) ⟶ pullback δ g)
      (t : fiber (xη ≫ pη) ≅ fiber (xs ≫ ps))
      (sp : π₁ᵉᵗ(xη) →ₜ* π₁ᵉᵗ(xs)),
      (∀ a, fundamentalGroupHom ps xs (sp a) = continuousConjAut t (fundamentalGroupHom pη xη a)) ∧
      Function.Surjective sp ∧
      FiniteSpecializationFactorCriterion (MixedAbelianProSigma.map sigma sp) := by
  intro g γ δ pη ps
  obtain ⟨hC, hDVR, hHens, hComp, hSep, Ω, hΩ, hΩclosed, _, η', _, hdata⟩ :=
    exists_dvrCompletionFamilyComparison D f p η o
  let C := AdicCompletion (maximalIdeal D) D
  let q := Spec.algebraMap D C
  let ĝ := pullback.fst q g
  let : Algebra (FractionRing C) Ω := η'.toAlgebra
  let : Algebra C Ω := (η'.comp (algebraMap C (FractionRing C))).toAlgebra
  let : IsScalarTower C (FractionRing C) Ω := IsScalarTower.of_algebraMap_eq' rfl
  let γ' := Spec.algebraMap C Ω
  let o' := o.comp (dvrCompletionResidueEquiv D).symm.toRingHom
  let δ' := Spec.map (CommRingCat.ofHom (o'.comp (residue C)))
  obtain ⟨qη, qs, _, hη, _, hs, hηEq, hsEq, hClosedEq, _⟩ := hdata
  let : (FiniteEtale.pullback qη).IsEquivalence := hηEq
  let : (FiniteEtale.pullback qs).IsEquivalence := hsEq
  let : (FiniteEtale.pullback (pullback.snd δ' ĝ)).IsEquivalence := hClosedEq
  let : IsProper g := inferInstanceAs (IsProper (pullback.fst p f))
  let : Smooth g := inferInstanceAs (Smooth (pullback.fst p f))
  let : GeometricallyConnected g := inferInstanceAs (GeometricallyConnected (pullback.fst p f))
  let : IsProper ĝ := inferInstanceAs (IsProper (pullback.fst q g))
  let : Smooth ĝ := inferInstanceAs (Smooth (pullback.fst q g))
  let : GeometricallyConnected ĝ := inferInstanceAs (GeometricallyConnected (pullback.fst q g))
  let : GeometricallyIntegral ĝ := Smooth.geometricallyIntegral_of_geometricallyConnected ĝ
  let : IsIntegral (pullback q g : Scheme) :=
    GeometricallyIntegral.isIntegral_of_isLocallyNoetherian ĝ
  let : IsNormalIntegral (pullback q g : Scheme) := Smooth.isNormalIntegral_of_isIntegral ĝ
  let : CharP (ResidueField C) c :=
    ((dvrCompletionResidueEquiv D).toRingHom.charP_iff (dvrCompletionResidueEquiv D).injective c).mp
      inferInstance
  let : ConnectedSpace (pullback ĝ γ' : Scheme) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.snd ĝ γ')
  let : ConnectedSpace (pullback ĝ δ' : Scheme) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.snd ĝ δ')
  let : ConnectedSpace (pullback q g : Scheme) :=
    (FiniteEtale.connectedSpace_iff_of_pullback_full (pullback.snd δ' ĝ)).mp
      (GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.fst δ' ĝ))
  obtain ⟨Ωη, hΩη, hΩηa, ⟨xη⟩⟩ := exists_algebraicallyClosedPoint (pullback ĝ γ')
  obtain ⟨Ωs, hΩs, hΩsa, ⟨xs⟩⟩ := exists_algebraicallyClosedPoint (pullback ĝ δ')
  let jη := pullback.fst ĝ γ'
  let js := pullback.fst ĝ δ'
  obtain ⟨t⟩ := nonempty_fiber_iso (xη ≫ jη) (xs ≫ js)
  have hδ' : δ' = Spec.map (CommRingCat.ofHom o') ≫
      Spec.map (CommRingCat.ofHom (residue C)) :=
    Spec.map_comp (CommRingCat.ofHom (residue C)) (CommRingCat.ofHom o')
  let spHat := properCompleteGeometricSpecializationHom C ĝ δ' o' hδ' γ' xη xs t
  have hsp := properCompleteGeometricSpecializationHom_surjective C ĝ δ' o' hδ' γ' xη xs t
  have hfin := properComplete_geometricSpecialization_mixed_finiteCriterion C (FractionRing C) Ω
    c ĝ δ' o' hδ' xη xs t sigma hc
  let Qη := (pullbackSymmetry ĝ γ').hom ≫ qη
  let Qs := (pullbackSymmetry ĝ δ').hom ≫ qs
  let l := pullback.snd q g ≫ pullback.snd p f
  let : (FiniteEtale.pullback Qη).IsEquivalence :=
    finiteEtale_pullback_symmetry_comp_isEquivalence ĝ γ' qη
  let : (FiniteEtale.pullback Qs).IsEquivalence :=
    finiteEtale_pullback_symmetry_comp_isEquivalence ĝ δ' qs
  have hηq : qη ≫ pη = pullback.snd γ' ĝ ≫ l := hη
  have hsq : qs ≫ ps = pullback.snd δ' ĝ ≫ l := hs
  have hη' : Qη ≫ pη = jη ≫ l := by
    change ((pullbackSymmetry ĝ γ').hom ≫ qη) ≫ pη = jη ≫ l
    rw [Category.assoc, hηq, pullbackSymmetry_hom_comp_snd_assoc]
  have hs' : Qs ≫ ps = js ≫ l := by
    change ((pullbackSymmetry ĝ δ').hom ≫ qs) ≫ ps = js ≫ l
    rw [Category.assoc, hsq, pullbackSymmetry_hom_comp_snd_assoc]
  obtain ⟨tOld, sp, hTriangle, _, hSurj, hCrit⟩ :=
    exists_transportGeometricSpecialization_finiteCriterion
      Qη Qs jη js pη ps l hη' hs' xη xs t spHat
      (properCompleteGeometricSpecializationHom_triangle C ĝ δ' o' hδ' γ' xη xs t)
      sigma hfin hsp
  exact ⟨Ωη, hΩη, hΩηa, Ωs, hΩs, hΩsa, xη ≫ Qη, xs ≫ Qs, tOld, sp, hTriangle, hSurj, hCrit⟩

end AnabelianGeometry.WeightFiltration
