/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRMixedFibreComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitMarkedProperFibre
public import Nyll.SchemeTheory.LocalGeometry.DVRStalks
public import Nyll.SchemeTheory.RingTheory.RegularLocal.RegularLocalTrace
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.ReducedLocalBase
public import Nyll.SchemeTheory.Divisors.LocalComplement

/-! # Mixed specialization for a split marked curve over a complete DVR -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.RelPicard AlgebraicCurve
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups.Tame
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Kummer
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open NeronModelInfra GoodReductionJacobian

namespace AnabelianGeometry.WeightFiltration

/-- The two actual fibres of a split marked complete DVR model admit
the comparison on the tame mixed group and the full abelianization. -/
theorem exists_splitMarkedDVR_mixedSpecialization
    {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
    (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsAlgClosed (IsLocalRing.ResidueField R)] [Algebra R L] [IsScalarTower R E L]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
    {C : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
    (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
    {J : Type} [Finite J] (m : J → SchemeHomOver (𝟙 (Spec (.of R))) c) (j₀ : J)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (m i).val) (Set.range (m j).val))
    (hI : (I.support : Set C) = ⋃ j, Set.range (m j).val)
    (sigma : Set ℕ) (hSigma : p ∉ sigma) :
    let O := I.supportComplement
    let η := Spec.algebraMap R L
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let Uη := pullback η (O.ι ≫ c)
    let Uₛ := pullback s (O.ι ≫ c)
    let Cₛ := pullback c s
    let cₛ := pullback.snd c s
    ∃ (_ : IsIntegral C) (_ : Nonempty O) (_ : IsIntegral Uη)
      (_ : IsIntegral Uₛ) (_ : IsIntegral Cₛ)
      (_ : Algebra (IsLocalRing.ResidueField R) Cₛ.functionField)
      (M : CurveModel (IsLocalRing.ResidueField R) Cₛ.functionField)
      (e : M.C ≅ Cₛ) (j : Uₛ ⟶ M.C) (_ : IsOpenImmersion j),
      e.hom ≫ cₛ = M.toBase ∧
      j ≫ M.toBase = pullback.fst s (O.ι ≫ c) ∧
      j ≫ e.hom ≫ pullback.fst c s = pullback.snd s (O.ι ≫ c) ≫ O.ι ∧
      let x := Uη.genericExtensionMorphism (SeparableClosure Uη.functionField)
      let y := Uₛ.genericExtensionMorphism (SeparableClosure Uₛ.functionField)
      let a := pullback.snd η (O.ι ≫ c)
      let b := pullback.snd s (O.ι ≫ c)
      let A := π₁ᵉᵗ(x)
      let G := π₁ᵗ(M.toBase, j, y)
      let q := tameProjection M.toBase j y
      let N := MixedAbelianProSigma.Quotient (G := G) sigma
      let Mη := MixedAbelianProSigma.Quotient (G := A) sigma
      ∃ (t : fiber (x ≫ a) ≅ fiber (y ≫ b))
        (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
        (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G)
        (u : π₁ᵉᵗ(y ≫ b) →ₜ* N) (sp : Mη →ₜ* N),
        let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
          (fundamentalGroupHom a x)
        let f := TopologicalAbelianization.lift (r.comp α)
        (∀ v, r (fundamentalGroupHom b y v) = TopologicalAbelianization.mk G (q v)) ∧
        (∀ v, (primaryQuotientPair p (TopologicalAbelianization G) (r v)).1 =
          rₚ (fundamentalGroupHom O.ι (y ≫ b) v)) ∧
        HasSmoothProperQuotientCompactifications c O (y ≫ b) r ∧
        u.comp (fundamentalGroupHom b y) = (MixedAbelianProSigma.mk sigma).comp q ∧
        (TopologicalAbelianization.mkₜ N).comp u =
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r ∧
        sp.comp (MixedAbelianProSigma.mk sigma) = u.comp α ∧
        Function.Surjective sp ∧ FiniteSpecializationFactorCriterion sp ∧
        Function.Surjective f ∧
        HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) f.ker ∧
        f.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ)
          (TopologicalAbelianization A) ∧
        (TopologicalAbelianization.map sp).comp
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)) =
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp f := by
  intro O η s Uη Uₛ Cₛ cₛ
  let q (j : J) := (m j).val
  have hq (j : J) : q j ≫ c = 𝟙 _ := (m j).property
  obtain ⟨_, hUη, _, _, _, _, _, _, _, _, _, _⟩ :=
    exists_splitMarkedProperFibre c I q hq hI η
  obtain ⟨hCs, hUs, hNcs, hNus, hNo, j, hj, hQc, hQs, hja, hjd, _⟩ :=
    exists_splitMarkedProperFibre c I q hq hI s
  let _ : IsOpenImmersion j := hj
  let _ : QuasiCompact j := hQc
  let _ : QuasiSeparated j := hQs
  let _ : Nonempty O := ⟨pullback.snd η (O.ι ≫ c) (Classical.choice (inferInstance : Nonempty Uη))⟩
  let _ : Smooth c := (inferInstance : SmoothOfRelativeDimension 1 c).smooth
  let _ : GeometricallyIntegral c := Smooth.geometricallyIntegral_of_geometricallyConnected c
  let _ : IsIntegral C := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian c
  let _ : IsNormalIntegral C := IsNormalIntegral.of_stalks C fun z => by
    let _ : IsRegularLocalRing (C.presheaf.stalk z) :=
      Smooth.isRegularLocalRing_stalk_of_isDiscreteValuationRing R c z
    exact SchemeTheory.isIntegrallyClosed_of_isRegularLocalRing _
  let _ : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  let _ : IsIntegral O := isIntegral_of_isOpenImmersion O.ι
  have hO : (O : Set C) = (I.support : Set C)ᶜ := rfl
  have hRange : (Set.range O.ι)ᶜ = ⋃ j, Set.range (m j).val := by
    rw [Scheme.Opens.range_ι, hO, compl_compl, hI]
  let _ : SmoothOfRelativeDimension 1 cₛ :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback c s) inferInstance
  let _ : IsProper cₛ := inferInstance
  let _ : Algebra (IsLocalRing.ResidueField R) Cₛ.functionField :=
    (baseToFunctionField cₛ).toAlgebra
  let M := CurveModel.ofSmoothProperCurve cₛ
  let e : M.C ≅ Cₛ := Iso.refl _
  let _ : IsNormalIntegral M.C := hNcs
  let jM : Uₛ ⟶ M.C := j
  let _ : IsOpenImmersion jM := hj
  let _ : QuasiCompact jM := hQc
  let _ : QuasiSeparated jM := hQs
  let x := Uη.genericExtensionMorphism (SeparableClosure Uη.functionField)
  let y := Uₛ.genericExtensionMorphism (SeparableClosure Uₛ.functionField)
  let a := pullback.snd η (O.ι ≫ c)
  let b := pullback.snd s (O.ι ≫ c)
  obtain ⟨t⟩ := nonempty_fiber_iso (x ≫ a) (y ≫ b)
  obtain ⟨D, ⟨hD⟩, hDS, hDP, _⟩ := exists_representsRelSubPic_of_reducedLocalRing R c (m j₀)
  let _ : Smooth D.toBase := hDS
  let _ : IsProper D.toBase := hDP
  let jI := Iso.refl Uη
  have hjI : a = jI.hom ≫ a := (Category.id_comp a).symm
  have hjE : jM ≫ e.hom = j := Category.comp_id j
  have hSquare : b ≫ O.ι = jM ≫ e.hom ≫ pullback.fst c s :=
    hja.symm.trans (((Category.assoc jM e.hom (pullback.fst c s)).symm.trans
      (congrArg (fun l : Uₛ ⟶ Cₛ => l ≫ pullback.fst c s) hjE)).symm)
  obtain ⟨r, rₚ, u, sp, hr, hp, hC, hu, hAbRel, hsp, hSurj, hFactor,
    hAbSurj, hProP, hPrimeTo, hAb, _, _⟩ :=
    exists_markedCompleteDVR_mixedAndAbelianSpecialization_of_sourceIso
      R p c I O hO x M e jI a hjI jM hSquare hD m j₀ hdisj hRange t sigma hSigma
  have he : e.hom ≫ cₛ = M.toBase := Category.id_comp cₛ
  have hjBase : jM ≫ M.toBase = pullback.fst s (O.ι ≫ c) := hjd
  exact ⟨inferInstance, inferInstance, hUη, hUs, hCs, inferInstance, M, e, jM, inferInstance,
    he, hjBase, hSquare.symm,
    t, r, rₚ, u, sp, hr, hp, hC, hu, hAbRel, hsp, hSurj, hFactor,
    hAbSurj, hProP, hPrimeTo, hAb⟩

end AnabelianGeometry.WeightFiltration
