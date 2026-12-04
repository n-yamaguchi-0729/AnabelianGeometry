/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.RecoveredRetainedCandidateSpan
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.RecoveredPrimaryBoundaryWeight
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.RetainedCoverCoefficientTransport
public import Nyll.AnabelianGeometry.WeightFiltration.RecoveredCandidateCyclotomicKernel
public import Nyll.SchemeTheory.Pi1.FiniteEtale.Geometry
public import Mathlib.RingTheory.Etale.Field
public import Nyll.SchemeTheory.Pi1.FiniteEtale.Basic

/-!
# Actual primary candidate kernels after finite coefficient refinement

The original recovered cover and arithmetic marking are retained. The candidate exists only
in the actual geometric pro-p metabelian quotient; its coefficient class is transported
through the proved retained-cover equivalence.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC ProCGroups.Abelian
open ProCGroups.FiniteStepSolvableQuotients
open AlgebraicGeometry.SmoothProperCurve NeronModelInfra SchemeTheory

namespace AnabelianGeometry.WeightFiltration

private theorem retainedRefinement_congrHom_hom_snd
    {A B D : Scheme} {f₁ f₂ : A ⟶ D} {g₁ g₂ : B ⟶ D}
    (hf : f₁ = f₂) (hg : g₁ = g₂) :
    (Limits.pullback.congrHom hf hg).hom ≫ Limits.pullback.snd f₂ g₂ =
      Limits.pullback.snd f₁ g₁ := by
  simp only [Limits.pullback.congrHom_hom, Limits.pullback.lift_snd,
    Category.comp_id]

/-- Transport the original retained roots candidate through the recovered cover
over a fixed coefficient field, once the compactification weight is known. -/
private theorem retainedCandidate_kernel_of_recovered_weight
    (k E κ : Type) [Field k] [Field E]
    [Field κ] [IsAlgClosed κ]
    [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
    [IsSepClosure k κ] [IsSepClosure E κ]
    (X : Scheme) [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k))
    [ConnectedSpace (show Scheme from Limits.pullback (specMap k κ) f)]
    {C N : Scheme} [CompactSpace N] [QuasiSeparatedSpace N]
    (c : C ⟶ Spec (.of E)) (j : N ⟶ C) [IsOpenImmersion j]
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (a : N ⟶ X) [IsFiniteEtale a]
    (ha : a ≫ f = (j ≫ c) ≫ specMap k E)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Limits.pullback (specMap k κ) f)
    (W : FiniteEtale (Limits.pullback (specMap k κ) f)) [IsConnected W]
    (w : (fiber xi).obj W)
    (R : Limits.pullback (specMap E κ) (j ≫ c) ≅ W.left)
    (hscheme : (R.hom ≫ W.hom) ≫ Limits.pullback.snd (specMap k κ) f =
      Limits.pullback.snd (specMap E κ) (j ≫ c) ≫ a)
    [IsIntegral (Limits.pullback (specMap E κ) (j ≫ c))]
    (x : Spec (.of Ω) ⟶ Limits.pullback (specMap E κ) (j ≫ c))
    (hxR : x ≫ R.hom = (fiberObjEquivHom xi W w).left)
    (hweight : (compactificationAbelianizationMap
        (coefficientModelMap (specMap E κ) c j) x).toMonoidHom.ker =
      openCyclotomicSpan
        (fun σ : Gal(κ/E) => primeToRootsCoefficientMap κ κ σ.toRingHom)
        (fun σ => geometricAbelianGaloisAction E κ N (j ≫ c) x σ))
    (p : ℕ) [Fact p.Prime]
    {Q B : Type 1} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    (π : π₁ᵉᵗ(xi) →ₜ* Q)
    (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (H : OpenSubgroup (MaxSolvQuot Q 2))
    (hfirst : topDerivedTop Q 1 ≤
      (H : Subgroup (MaxSolvQuot Q 2)).comap (toMaxSolvQuot Q 2))
    (hstab : MulAction.stabilizer π₁ᵉᵗ(xi) w =
      (proPMetabelianCoverPreimage π H : Subgroup π₁ᵉᵗ(xi)))
    (β : π₁ᵉᵗ(xi ≫ Limits.pullback.snd (specMap k κ) f) →ₜ* B)
    (hβsurj : Function.Surjective β) (qB : B →ₜ* Gal(κ/k))
    (hβ : ∀ γ, qB (β γ) =
      arithmeticFundamentalGroupHom k κ f
        (xi ≫ Limits.pullback.snd (specMap k κ) f) γ)
    (ι : MaxSolvQuot Q 2 →ₜ* B) (hι : Function.Injective ι)
    (hdiagram : ∀ g : π₁ᵉᵗ(xi),
      β (fundamentalGroupHom (Limits.pullback.snd (specMap k κ) f) xi g) =
        ι (toMaxSolvQuot Q 2 (π g)))
    (J : ClosedSubgroup B)
    (hN : IsOpen ((Subgroup.normalizer (J : Set B)).map qB.toMonoidHom : Set Gal(κ/k)))
    (psiH : (primeToRootsSystem κ κ).inverseLimit →*
      (H : Subgroup (MaxSolvQuot Q 2)))
    (hcycl : ∀ γ ∈ Subgroup.normalizer (J : Set B), ∀ t,
      ι (psiH (primeToRootsCoefficientMap κ κ (qB γ).toRingHom t)) =
        γ * ι (psiH t) * γ⁻¹) :
    ∃ (hgeo : x ≫ (R.hom ≫ W.hom) = xi)
      (eCover : π₁ᵉᵗ(x) ≃ₜ*
        (proPMetabelianCoverPreimage π H : Subgroup π₁ᵉᵗ(xi))),
      (∀ v, (eCover v : π₁ᵉᵗ(xi)) =
        pointedFundamentalGroupHom (R.hom ≫ W.hom) x xi hgeo v) ∧
      let Eco := retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst eCover
        (ContinuousMulEquiv.refl (H : Subgroup (MaxSolvQuot Q 2)))
      ∀ t, Eco.symm (TopologicalAbelianization.mk _ (psiH t)) ∈
        (AbelianProPQuotient.map p
          (fundamentalGroupHom (coefficientModelMap (specMap E κ) c j) x)).toMonoidHom.ker := by
  let pY := Limits.pullback.snd (specMap E κ) (j ≫ c)
  let pX := Limits.pullback.snd (specMap k κ) f
  obtain ⟨hgeo, hpoint, e, he, heval, _haction⟩ :=
    recoveredPoint_stabilizerEquiv_arithmeticAction E κ N (j ≫ c)
      pX xi W w (R.hom ≫ W.hom) a hscheme R rfl x hxR
  let eEq : MulAction.stabilizer π₁ᵉᵗ(xi) w ≃ₜ*
      (proPMetabelianCoverPreimage π H : Subgroup π₁ᵉᵗ(xi)) :=
    { toMulEquiv := MulEquiv.subgroupCongr hstab
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let eCover := e.trans eEq
  let coverMap := pointedFundamentalGroupHom a (x ≫ pY) (xi ≫ pX) hpoint
  let g : π₁ᵉᵗ(x) →ₜ* B := (β.comp coverMap).comp (fundamentalGroupHom pY x)
  let jH : (H : Subgroup (MaxSolvQuot Q 2)) →ₜ* B :=
    ι.comp (ContinuousMonoidHom.subtype (H : Subgroup (MaxSolvQuot Q 2)))
  have hjH : Function.Injective jH := hι.comp Subtype.val_injective
  have hsquare (v : π₁ᵉᵗ(x)) :
      g v = jH (proPMetabelianCoverProjection π H (eCover v)) := by
    change β (coverMap (fundamentalGroupHom pY x v)) =
      ι (toMaxSolvQuot Q 2 (π (e v : π₁ᵉᵗ(xi))))
    rw [← heval v, hdiagram]
  let eImage := retainedCoverImageEquiv p π hπ H eCover jH hjH g hsquare
  let Eimage := retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst
    eCover eImage
  let Eco := retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst eCover
    (ContinuousMulEquiv.refl (H : Subgroup (MaxSolvQuot Q 2)))
  let psiImage := eImage.toMonoidHom.comp psiH
  have hEimage (v : π₁ᵉᵗ(x)) : Eimage (AbelianProPQuotient.mk p _ v) =
      TopologicalAbelianization.mk _
        (recoveredGeometricImageProjection E κ N (j ≫ c) x (β.comp coverMap) v) := by
    change retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst eCover eImage
      (AbelianProPQuotient.mk p _ v) = _
    rw [retainedCoverCoefficientEquivOfIdentifications_apply_mk]
    apply congrArg (TopologicalAbelianization.mk _)
    apply Subtype.ext
    exact (retainedCoverImageEquiv_coe p π hπ H eCover jH hjH g hsquare _).trans
      (hsquare v).symm
  have hpsiImage (t : (primeToRootsSystem κ κ).inverseLimit) :
      (psiImage t : B) = ι (psiH t) :=
    retainedCoverImageEquiv_coe p π hπ H eCover jH hjH g hsquare (psiH t)
  have hcyclImage : ∀ γ ∈ Subgroup.normalizer (J : Set B), ∀ s,
      (psiImage (primeToRootsCoefficientMap κ κ (qB γ).toRingHom s) : B) =
        γ * (psiImage s : B) * γ⁻¹ := by
    intro γ hγ s
    rw [hpsiImage, hpsiImage]
    exact hcycl γ hγ s
  have hinverse (t : (primeToRootsSystem κ κ).inverseLimit) :
      Eimage.symm (TopologicalAbelianization.mk _ (psiImage t)) =
        Eco.symm (TopologicalAbelianization.mk _ (psiH t)) :=
    retainedCoverCoefficient_inverse_image p π hπ H hfirst eCover eImage (psiH t)
  have hprimary := recovered_primary_kernel_of_full_weight E κ c j x p hweight
  refine ⟨hgeo, eCover, he, ?_⟩
  change ∀ t, Eco.symm (TopologicalAbelianization.mk _ (psiH t)) ∈
    (AbelianProPQuotient.map p
      (fundamentalGroupHom (coefficientModelMap (specMap E κ) c j) x)).toMonoidHom.ker
  intro t
  rw [hprimary, ← hinverse t]
  exact recoveredRetainedCandidate_mem_primary_span k E κ X f N (j ≫ c) a ha
    xi x hpoint p β hβsurj qB hβ J hN Eimage hEimage psiImage hcyclImage t

/-- The actual finite refinement retains the original candidate and coefficient map. -/
theorem exists_finiteIntermediateField_retainedCandidate_primaryKernel
    (k E κ : Type) [Field k] [Field E] [CharZero E] [Field.FG E]
    [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
    [IsSepClosure k κ] [IsSepClosure E κ]
    (X : Scheme) [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k))
    [ConnectedSpace (show Scheme from Limits.pullback (specMap k κ) f)]
    {C N : Scheme} [CompactSpace N] [QuasiSeparatedSpace N]
    (c : C ⟶ Spec (.of E)) (j : N ⟶ C) [IsOpenImmersion j]
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (a : N ⟶ X) [IsFiniteEtale a]
    (ha : a ≫ f = (j ≫ c) ≫ specMap k E)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Limits.pullback (specMap k κ) f)
    (W : FiniteEtale (Limits.pullback (specMap k κ) f)) [IsConnected W]
    [IsIntegral W.left] [Algebra W.left.functionField Ω]
    [IsSepClosure W.left.functionField Ω]
    (w : (fiber xi).obj W)
    (hw : W.left.genericExtensionMorphism Ω = (fiberObjEquivHom xi W w).left)
    (R : Limits.pullback (specMap E κ) (j ≫ c) ≅ W.left)
    (hscheme : (R.hom ≫ W.hom) ≫ Limits.pullback.snd (specMap k κ) f =
      Limits.pullback.snd (specMap E κ) (j ≫ c) ≫ a)
    (p : ℕ) [Fact p.Prime]
    {Q B : Type 1} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    (π : π₁ᵉᵗ(xi) →ₜ* Q)
    (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (H : OpenSubgroup (MaxSolvQuot Q 2))
    (hfirst : topDerivedTop Q 1 ≤
      (H : Subgroup (MaxSolvQuot Q 2)).comap (toMaxSolvQuot Q 2))
    (hstab : MulAction.stabilizer π₁ᵉᵗ(xi) w =
      (proPMetabelianCoverPreimage π H : Subgroup π₁ᵉᵗ(xi)))
    (β : π₁ᵉᵗ(xi ≫ Limits.pullback.snd (specMap k κ) f) →ₜ* B)
    (hβsurj : Function.Surjective β) (qB : B →ₜ* Gal(κ/k))
    (hβ : ∀ γ, qB (β γ) =
      arithmeticFundamentalGroupHom k κ f
        (xi ≫ Limits.pullback.snd (specMap k κ) f) γ)
    (ι : MaxSolvQuot Q 2 →ₜ* B) (hι : Function.Injective ι)
    (hdiagram : ∀ g : π₁ᵉᵗ(xi),
      β (fundamentalGroupHom (Limits.pullback.snd (specMap k κ) f) xi g) =
        ι (toMaxSolvQuot Q 2 (π g)))
    (J : ClosedSubgroup B)
    (hN : IsOpen ((Subgroup.normalizer (J : Set B)).map qB.toMonoidHom : Set Gal(κ/k)))
    (psiH : (primeToRootsSystem κ κ).inverseLimit →*
      (H : Subgroup (MaxSolvQuot Q 2)))
    (hcycl : ∀ γ ∈ Subgroup.normalizer (J : Set B), ∀ t,
      ι (psiH (primeToRootsCoefficientMap κ κ (qB γ).toRingHom t)) =
        γ * ι (psiH t) * γ⁻¹) :
    ∃ (F : IntermediateField E κ) (_ : FiniteDimensional E F),
      let phiF := specMap E F
      let NF : Scheme := Limits.pullback phiF (j ≫ c)
      let CF : Scheme := Limits.pullback c phiF
      let cF : CF ⟶ Spec (.of F) := Limits.pullback.snd c phiF
      let jF : NF ⟶ CF :=
        coefficientModelMap phiF c j ≫ (Limits.pullbackSymmetry phiF c).hom
      ∃ hjF : jF ≫ cF = Limits.pullback.fst phiF (j ≫ c),
        let RF : Limits.pullback (specMap F κ) (jF ≫ cF) ≅ W.left :=
          Limits.pullback.congrHom rfl hjF ≪≫
            constantFieldTowerIso E κ F N (j ≫ c) ≪≫ R
        let : IsIntegral (show Scheme from
            Limits.pullback (specMap F κ) (jF ≫ cF)) :=
          IsIntegral.of_isIso RF.inv
        let x := W.left.genericExtensionMorphism Ω ≫ RF.inv
        ∃ (hgeo : x ≫ (RF.hom ≫ W.hom) = xi)
          (eCover : π₁ᵉᵗ(x) ≃ₜ*
            (proPMetabelianCoverPreimage π H : Subgroup π₁ᵉᵗ(xi))),
          (∀ v, (eCover v : π₁ᵉᵗ(xi)) =
            pointedFundamentalGroupHom (RF.hom ≫ W.hom) x xi hgeo v) ∧
          let Eco := retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst eCover
            (ContinuousMulEquiv.refl (H : Subgroup (MaxSolvQuot Q 2)))
          ∀ t, Eco.symm (TopologicalAbelianization.mk _ (psiH t)) ∈
            (AbelianProPQuotient.map p (fundamentalGroupHom
              (coefficientModelMap (specMap F κ) cF jF) x)).toMonoidHom.ker := by
  obtain ⟨F, hF, hjF, _hxF, hweight⟩ :=
    exists_finiteIntermediateField_recovered_compactification_weight
      E κ c j R (Omega := Ω)
  let : FiniteDimensional E F := hF
  let : IsSepClosure F κ :=
    ⟨IsSepClosure.sep_closed E,
      Algebra.isSeparable_tower_top_of_isSeparable E F κ⟩
  let : Algebra k F := ((algebraMap E F).comp (algebraMap k E)).toAlgebra
  let : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower k F κ := by
    apply IsScalarTower.of_algebraMap_eq'
    ext b
    exact IsScalarTower.algebraMap_apply k E κ b
  let phiF := specMap E F
  let NF : Scheme := Limits.pullback phiF (j ≫ c)
  let CF : Scheme := Limits.pullback c phiF
  let cF : CF ⟶ Spec (.of F) := Limits.pullback.snd c phiF
  let jF : NF ⟶ CF :=
    coefficientModelMap phiF c j ≫ (Limits.pullbackSymmetry phiF c).hom
  let RF : Limits.pullback (specMap F κ) (jF ≫ cF) ≅ W.left :=
    Limits.pullback.congrHom rfl hjF ≪≫
      constantFieldTowerIso E κ F N (j ≫ c) ≪≫ R
  let : IsIntegral (show Scheme from Limits.pullback (specMap F κ) (jF ≫ cF)) :=
    IsIntegral.of_isIso RF.inv
  let : CompactSpace NF := inferInstance
  let : QuasiSeparatedSpace NF :=
    quasiSeparatedSpace_of_quasiSeparated (Limits.pullback.snd phiF (j ≫ c))
  let aF : NF ⟶ X := Limits.pullback.snd phiF (j ≫ c) ≫ a
  let : Algebra.Etale E F :=
    ⟨Algebra.FormallyEtale.of_isSeparable E F,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let : IsFiniteEtale phiF := by
    change IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap E F)))
    rw [IsFiniteEtale.SpecMap_iff, CommRingCat.hom_ofHom,
      RingHom.finiteEtale_algebraMap_iff]
    exact ⟨⟩
  let : IsFiniteEtale aF := by
    dsimp only [aF]
    infer_instance
  let pY := Limits.pullback.snd (specMap E κ) (j ≫ c)
  let piN := Limits.pullback.snd phiF (j ≫ c)
  let pYF := Limits.pullback.snd (specMap F κ) (jF ≫ cF)
  let T : Limits.pullback (specMap F κ) (jF ≫ cF) ≅
      Limits.pullback (specMap E κ) (j ≫ c) :=
    Limits.pullback.congrHom rfl hjF ≪≫
      constantFieldTowerIso E κ F N (j ≫ c)
  have hT : T.hom ≫ pY = pYF ≫ piN := by
    let eF : Limits.pullback (specMap F κ) (jF ≫ cF) ≅
        Limits.pullback (specMap F κ) (Limits.pullback.fst phiF (j ≫ c)) :=
      Limits.pullback.congrHom rfl hjF
    have heF : eF.hom ≫
        Limits.pullback.snd (specMap F κ) (Limits.pullback.fst phiF (j ≫ c)) =
          pYF :=
      retainedRefinement_congrHom_hom_snd rfl hjF
    calc
      T.hom ≫ pY = eF.hom ≫
          ((constantFieldTowerIso E κ F N (j ≫ c)).hom ≫ pY) :=
        Category.assoc eF.hom (constantFieldTowerIso E κ F N (j ≫ c)).hom pY
      _ = eF.hom ≫
          (Limits.pullback.snd (specMap F κ)
            (Limits.pullback.fst phiF (j ≫ c)) ≫ piN) :=
        congrArg (fun m => eF.hom ≫ m)
          (constantFieldTowerIso_hom_snd E κ F N (j ≫ c))
      _ = (eF.hom ≫ Limits.pullback.snd (specMap F κ)
          (Limits.pullback.fst phiF (j ≫ c))) ≫ piN :=
        (Category.assoc _ _ _).symm
      _ = pYF ≫ piN := congrArg (fun m => m ≫ piN) heF
  have hschemeF : (RF.hom ≫ W.hom) ≫ Limits.pullback.snd (specMap k κ) f =
      pYF ≫ aF := by
    calc
      (RF.hom ≫ W.hom) ≫ Limits.pullback.snd (specMap k κ) f =
          T.hom ≫ ((R.hom ≫ W.hom) ≫ Limits.pullback.snd (specMap k κ) f) := by
        change (((Limits.pullback.congrHom rfl hjF).hom ≫
          ((constantFieldTowerIso E κ F N (j ≫ c)).hom ≫ R.hom)) ≫ W.hom) ≫
            Limits.pullback.snd (specMap k κ) f =
          ((Limits.pullback.congrHom rfl hjF).hom ≫
            (constantFieldTowerIso E κ F N (j ≫ c)).hom) ≫
              ((R.hom ≫ W.hom) ≫ Limits.pullback.snd (specMap k κ) f)
        simp only [Category.assoc]
      _ = T.hom ≫ (pY ≫ a) := congrArg (fun m => T.hom ≫ m) hscheme
      _ = (T.hom ≫ pY) ≫ a := (Category.assoc _ _ _).symm
      _ = (pYF ≫ piN) ≫ a := congrArg (fun m => m ≫ a) hT
      _ = pYF ≫ aF := Category.assoc _ _ _
  have hphi : phiF ≫ specMap k E = specMap k F := by
    dsimp only [phiF, specMap]
    rw [← Spec.map_comp]
    rfl
  have haF : aF ≫ f = (jF ≫ cF) ≫ specMap k F := by
    calc
      aF ≫ f = piN ≫ (a ≫ f) := Category.assoc _ _ _
      _ = piN ≫ ((j ≫ c) ≫ specMap k E) := congrArg (fun m => piN ≫ m) ha
      _ = (piN ≫ (j ≫ c)) ≫ specMap k E := (Category.assoc _ _ _).symm
      _ = (Limits.pullback.fst phiF (j ≫ c) ≫ phiF) ≫ specMap k E := by
        rw [Limits.pullback.condition]
      _ = Limits.pullback.fst phiF (j ≫ c) ≫ (phiF ≫ specMap k E) :=
        Category.assoc _ _ _
      _ = (jF ≫ cF) ≫ specMap k F := by rw [hphi, hjF]
  let x := W.left.genericExtensionMorphism Ω ≫ RF.inv
  have hxR : x ≫ RF.hom = (fiberObjEquivHom xi W w).left := by
    simpa only [x, Category.assoc, Iso.inv_hom_id, Category.comp_id] using hw
  let : IsProper cF := inferInstance
  let : SmoothOfRelativeDimension 1 cF := inferInstance
  let : GeometricallyIntegral cF := inferInstance
  let : IsOpenImmersion (coefficientModelMap phiF c j) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme from @IsOpenImmersion))
      (coefficientBaseChange_isPullback phiF c j).flip (inferInstance : IsOpenImmersion j)
  let : IsOpenImmersion jF := by dsimp only [jF]; infer_instance
  refine ⟨F, hF, hjF, ?_⟩
  exact retainedCandidate_kernel_of_recovered_weight k F κ X f cF jF aF haF
    xi W w RF hschemeF x hxR hweight p π hπ H hfirst hstab β hβsurj qB hβ
    ι hι hdiagram J hN psiH hcycl

end AnabelianGeometry.WeightFiltration
