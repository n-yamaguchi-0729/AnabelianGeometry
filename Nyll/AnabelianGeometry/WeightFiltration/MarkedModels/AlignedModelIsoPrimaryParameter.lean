module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.BoundaryPrimeParameterPointwise
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.LinearModelInertiaParameter
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.MarkedPrimaryRepresentativeNaturality
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison

/-!
# The marked primary comparison of an aligned model isomorphism

The actual scheme isomorphism carries each boundary parameter to the
identical parameter at its corresponding boundary place. The original
arithmetic fibre comparison induces this primary map.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] proCResidualCore_isClosed

local instance compactAlignedModelKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- At the aligned original points, the arithmetic representative of
a scheme isomorphism preserves the roots parameter on each actual
geometric boundary place. -/
theorem exists_aligned_modelIso_markedPrimary_boundary_parameter
    {k κ F L Ω Λ : Type}
    [Field k] [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    [Field F] [Field L] [Algebra κ F] [Algebra κ L] [Field Ω] [Field Λ]
    [Algebra κ Ω] [Algebra κ Λ]
    [IsSepClosed Ω] [IsSepClosed Λ]
    {X Y : Scheme} [ConnectedSpace X] [ConnectedSpace Y]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (I : X ≅ Y) (hI : I.hom ≫ g = f)
    (M : CurveModel κ F) (N : CurveModel κ L) :
    let A := Spec.algebraMap k κ
    let U := Limits.pullback A f
    let V := Limits.pullback A g
    let J := coefficientBaseChangeSchemeIso A f g I hI
    ∀ [IsIntegral U] [IsIntegral V] [CompactSpace U] [CompactSpace V]
      (jU : U ⟶ M.C) (jV : V ⟶ N.C) [IsOpenImmersion jU] [IsOpenImmersion jV]
      (hjU : DenseRange jU) (hjV : DenseRange jV)
      [Algebra F U.functionField] [Algebra L V.functionField]
      (hfieldU : algebraMap F U.functionField = (jU.functionFieldMap hjU).comp M.ffEquiv.toRingHom)
      (hfieldV : algebraMap L V.functionField = (jV.functionFieldMap hjV).comp N.ffEquiv.toRingHom)
      [Algebra U.functionField Ω] [Algebra V.functionField Λ] [Algebra F Ω] [Algebra L Λ]
      [IsScalarTower κ F Ω] [IsScalarTower κ L Λ]
      [IsScalarTower F U.functionField Ω] [IsScalarTower L V.functionField Λ]
      [Module.IsTorsionFree U.functionField Ω] [Module.IsTorsionFree V.functionField Λ]
      [IsAlgClosure U.functionField Ω] [IsAlgClosure V.functionField Λ]
      [IsSepClosure U.functionField Ω] [IsSepClosure V.functionField Λ]
      [IsSepClosure F Ω] [IsSepClosure L Λ]
      [∀ v : M.openBoundaryPlaces jU, Algebra v.val.toValuationSubring Ω]
      [∀ v : M.openBoundaryPlaces jU, IsScalarTower v.val.toValuationSubring F Ω]
      [∀ v : M.openBoundaryPlaces jU, IsScalarTower κ v.val.toValuationSubring Ω]
      [∀ w : N.openBoundaryPlaces jV, Algebra w.val.toValuationSubring Λ]
      [∀ w : N.openBoundaryPlaces jV, IsScalarTower w.val.toValuationSubring L Λ]
      [∀ w : N.openBoundaryPlaces jV, IsScalarTower κ w.val.toValuationSubring Λ]
      (Q : ∀ v : M.openBoundaryPlaces jU,
        Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
      (P : ∀ w : N.openBoundaryPlaces jV,
        Ideal (normalizationCommAlgCat w.val.toValuationSubring Λ))
      [∀ v, (Q v).IsMaximal] [∀ w, (P w).IsMaximal]
      (C : M.C ≅ N.C) (_hC : C.hom ≫ N.toBase = M.toBase)
      (hi : J.hom ≫ jV = jU ≫ C.hom)
      (p : ℕ) [Fact p.Prime],
      let x := U.genericExtensionMorphism Ω
      let y := V.genericExtensionMorphism Λ
      let xA := x ≫ Limits.pullback.snd A f
      let yA := y ≫ Limits.pullback.snd A g
      let q₁ := arithmeticFundamentalGroupHom k κ f xA
      let q₂ := arithmeticFundamentalGroupHom k κ g yA
      let q₁' := (arithmeticProPMetabelianProjection p q₁).toMonoidHom
      let q₂' := (arithmeticProPMetabelianProjection p q₂).toMonoidHom
      let E₁ := geometricProPMetabelianKernelEquiv k κ X f x p
      let E₂ := geometricProPMetabelianKernelEquiv k κ Y g y p
      (∀ (a : Λ ≃ₐ[κ] Ω)
        (hpt : Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫ y = x ≫ J.hom),
        let t := eqToIso (congrArg fiber hpt.symm) ≪≫
          (fiberSourceIso y (Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op)).symm
        ∃ e : OverQuotientEquiv q₁.toMonoidHom q₂.toMonoidHom,
          (∃ u : fiber (xA ≫ I.hom) ≅ fiber yA, ∀ z,
            e.val z = continuousConjAut u (fundamentalGroupHom I.hom xA z)) ∧
          ∀ z : Aut (fiber x),
            e.val (fundamentalGroupHom (Limits.pullback.snd A f) x z) =
              fundamentalGroupHom (Limits.pullback.snd A g) y
                (continuousConjAut t (fundamentalGroupHom J.hom x z))) →
      ∃ e : OverQuotientEquiv q₁.toMonoidHom q₂.toMonoidHom,
        (∃ u : fiber (xA ≫ I.hom) ≅ fiber yA, ∀ z,
          e.val z = continuousConjAut u (fundamentalGroupHom I.hom xA z)) ∧
        let Φ := e.proPMetabelian p q₁ q₂
        let D := (E₁.trans (kernelContinuousMulEquiv Φ.val q₁' q₂' Φ.property)).trans E₂.symm
        ∀ (v : M.openBoundaryPlaces jU) (b : (primeToRootsSystem κ κ).inverseLimit),
          let w := boundaryPlaceEquivOfModelIso M N jU jV C J hi v
          metabelianInducedAbelianEquiv D
              (TopologicalAbelianization.map (ContinuousMonoidHom.quotientMk
                (proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber x))))
                (boundaryPlaceInertiaHom M jU hjU hfieldU Q v b)) =
            TopologicalAbelianization.map (ContinuousMonoidHom.quotientMk
              (proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber y))))
              (boundaryPlaceInertiaHom N jV hjV hfieldV P w b) := by
  intro A U V J iU iV cU cV jU jV ojU ojV hjU hjV
    aUF aVL hfieldU hfieldV aUΩ aVΛ aFΩ aLΛ tκU tκV tU tV
    tfU tfV clU clV seU seV seF seL algU towerUF towerUκ algV towerVL towerVκ
    Q P maxQ maxP C hC hi p pp x y xA yA q₁ q₂ q₁' q₂' E₁ E₂ hCompare
  obtain ⟨a, hpt, hInertia⟩ := exists_modelIso_boundaryInertiaLift_transport (Λ := Λ)
    M N jU jV hjU hjV hfieldU hfieldV Q C hC J hi
  let t := eqToIso (congrArg fiber hpt.symm) ≪≫
    (fiberSourceIso y (Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op)).symm
  obtain ⟨e, he, hSquare⟩ := hCompare a hpt
  let d := FullOuterEquiv.schemeIsoGroupEquiv x y J (pullbackFiberIso J.hom x ≪≫ t)
  have hd (z : Aut (fiber x)) :
      d z = continuousConjAut t (fundamentalGroupHom J.hom x z) := by
    rw [FullOuterEquiv.schemeIsoGroupEquiv_apply]
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  refine ⟨e, he, ?_⟩
  intro Φ D v b w
  obtain ⟨R, hR, hparam⟩ := hInertia v
  let : R.IsMaximal := hR
  have hsurj : Function.Surjective (algebraMap L V.functionField) := by
    rw [hfieldV]
    exact jV.functionFieldRingEquivOfIsOpenImmersion.surjective.comp N.ffEquiv.surjective
  let z := boundaryPlaceInertiaLift M jU hjU hfieldU Q v b
  let z' := genericPlaceInertiaHom V w.val R hsurj (placeInertiaConstantRootsEquiv κ L Λ w.val R b)
  have hroot : d z = z' := (hd z).trans (hparam b)
  have hD := markedPrimary_mk_natural k κ X Y f g x y p e d (fun z => (hSquare z).trans
    (congrArg (fundamentalGroupHom (Limits.pullback.snd A g) y) (hd z).symm)) z
  have hsource : boundaryPlaceInertiaHom M jU hjU hfieldU Q v b =
      TopologicalAbelianization.mk _ z := rfl
  have htarget : boundaryPlaceInertiaHom N jV hjV hfieldV P w b =
      TopologicalAbelianization.mk _ z' :=
    boundaryPlaceInertiaHom_apply_of_maximal N jV hjV hfieldV P w R hsurj b
  rw [hsource, htarget]
  exact hD.trans (congrArg
    (fun w : Aut (fiber y) => metabelianAbelianProjection _ (proPMetabelianMk p _ w)) hroot)

end AnabelianGeometry.WeightFiltration
