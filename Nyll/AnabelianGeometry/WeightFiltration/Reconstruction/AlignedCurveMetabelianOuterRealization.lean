module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.AlignedModelIsoPrimaryParameter
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.MetabelianOuterSchemeIsoPointChange
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimaryBoundaryDeterminesAbelianMap
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoAlignedAmbientComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SingleTargetSplitOuterRigidity

/-! # Realization of the original outer isomorphism after recovery -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace
open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra proCResidualCore_isClosed

local instance compactRealizationKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- Realization at the displaced points reflects to the original points
along the same two marked fibre comparisons. -/
theorem proPMetabelianOuterOfSchemeIso_eq_of_repointed
    (k : Type) [Field k] [CharZero k] (hfg : Field.FG k)
    {X Y : Scheme} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [GeometricallyConnected g]
    (I : X ≅ Y) (hI : I.hom ≫ g = f) (p : ℕ) [Fact p.Prime]
    {Ω Ω' Λ Λ' : Type}
    [Field Ω] [Field Ω'] [Field Λ] [Field Λ']
    [IsSepClosed Ω] [IsSepClosed Ω'] [IsSepClosed Λ] [IsSepClosed Λ']
    (x : Spec (.of Ω) ⟶ X) (x' : Spec (.of Ω') ⟶ X)
    (y : Spec (.of Λ) ⟶ Y) (y' : Spec (.of Λ') ⟶ Y)
    (s : fiber x ≅ fiber x') (t : fiber y ≅ fiber y') :
    let q := arithmeticFundamentalGroupHom k (AlgebraicClosure k) f x
    let q' := arithmeticFundamentalGroupHom k (AlgebraicClosure k) f x'
    let r := arithmeticFundamentalGroupHom k (AlgebraicClosure k) g y
    let r' := arithmeticFundamentalGroupHom k (AlgebraicClosure k) g y'
    ∀ (hs : ∀ z, q' (continuousConjAut s z) = q z)
      (ht : ∀ z, r' (continuousConjAut t z) = r z),
      let eX : OverQuotientEquiv q.toMonoidHom q'.toMonoidHom := ⟨continuousConjAut s, hs⟩
      let eY : OverQuotientEquiv r.toMonoidHom r'.toMonoidHom := ⟨continuousConjAut t, ht⟩
      let EX := eX.proPMetabelian p q q'
      let EY := eY.proPMetabelian p r r'
      ∀ Φ : OverQuotientEquiv (arithmeticProPMetabelianProjection p q).toMonoidHom
          (arithmeticProPMetabelianProjection p r).toMonoidHom,
        proPMetabelianOuterOfSchemeIso k f g I hI x' y' p =
          OuterEquiv.mk ((EX.symm.trans Φ).trans EY) →
        proPMetabelianOuterOfSchemeIso k f g I hI x y p = OuterEquiv.mk Φ := by
  intro q q' r r' hs ht eX eY EX EY Φ h
  let A := proPMetabelianOuterOfSchemeIso k f g I hI x y p
  let B := proPMetabelianOuterOfSchemeIso k f g I hI x' y' p
  let C := OuterEquiv.mk EX
  let D := OuterEquiv.mk EY
  have hnatural : C.trans B = A.trans D :=
    proPMetabelianOuterOfSchemeIso_change_points k hfg f g I hI p x x' y y' s t hs ht
  have hcomp : EX.trans ((EX.symm.trans Φ).trans EY) = Φ.trans EY := by
    rw [← OverQuotientEquiv.trans_assoc, ← OverQuotientEquiv.trans_assoc,
      OverQuotientEquiv.self_trans_symm, OverQuotientEquiv.refl_trans]
  have htransport : C.trans B = (OuterEquiv.mk Φ).trans D := by
    change C.trans (proPMetabelianOuterOfSchemeIso k f g I hI x' y' p) = _
    rw [h]
    exact congrArg OuterEquiv.mk hcomp
  have heq := congrArg (·.trans D.symm) (hnatural.symm.trans htransport)
  simpa only [OuterEquiv.trans_assoc, OuterEquiv.self_trans_symm, OuterEquiv.trans_refl] using heq

section Aligned

variable (k : Type) [Field k] [CharZero k]

local notation "κ" => AlgebraicClosure k

/-- A recovered isomorphism over the original field realizes the original
outer class once the aligned primary map sends each actual boundary parameter
to the identical parameter at the place of the recovered isomorphism.
A single finite split target model suffices for the final inner comparison. -/
theorem proPMetabelianOuterOfSchemeIso_eq_of_aligned_boundary_parameters
    (hfg : Field.FG k)
    {X Y : Scheme} [ConnectedSpace X] [ConnectedSpace Y]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) [GeometricallyConnected g]
    (I : X ≅ Y) (hI : I.hom ≫ g = f)
    {Ω Λ Ω' Λ' F L : Type}
    [Field Ω] [Field Λ] [Field Ω'] [Field Λ'] [Field F] [Field L]
    [IsSepClosed Ω] [IsSepClosed Λ] [IsSepClosed Ω'] [IsSepClosed Λ']
    [Algebra κ F] [Algebra κ L] [Algebra.EssFiniteType κ F] [IsCurveOver κ F]
    [Algebra k Ω'] [Algebra k Λ'] [Algebra κ Ω'] [Algebra κ Λ']
    [IsScalarTower k κ Ω'] [IsScalarTower k κ Λ']
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)
    (M : CurveModel κ F) (N : CurveModel κ L) (hg : genusFF κ F = 0)
    (p : ℕ) [Fact p.Prime] :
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
      [Algebra U.functionField Ω'] [Algebra V.functionField Λ'] [Algebra F Ω'] [Algebra L Λ']
      [IsScalarTower κ F Ω'] [IsScalarTower κ L Λ']
      [IsScalarTower F U.functionField Ω'] [IsScalarTower L V.functionField Λ']
      [Module.IsTorsionFree U.functionField Ω'] [Module.IsTorsionFree V.functionField Λ']
      [IsAlgClosure U.functionField Ω'] [IsAlgClosure V.functionField Λ']
      [IsSepClosure U.functionField Ω'] [IsSepClosure V.functionField Λ']
      [IsSepClosure F Ω'] [IsSepClosure L Λ']
      [∀ v : M.openBoundaryPlaces jU, Algebra v.val.toValuationSubring Ω']
      [∀ v : M.openBoundaryPlaces jU, IsScalarTower v.val.toValuationSubring F Ω']
      [∀ v : M.openBoundaryPlaces jU, IsScalarTower κ v.val.toValuationSubring Ω']
      [∀ w : N.openBoundaryPlaces jV, Algebra w.val.toValuationSubring Λ']
      [∀ w : N.openBoundaryPlaces jV, IsScalarTower w.val.toValuationSubring L Λ']
      [∀ w : N.openBoundaryPlaces jV, IsScalarTower κ w.val.toValuationSubring Λ']
      (Q : ∀ v : M.openBoundaryPlaces jU,
        Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω'))
      (P : ∀ w : N.openBoundaryPlaces jV,
        Ideal (normalizationCommAlgCat w.val.toValuationSubring Λ'))
      [∀ v, (Q v).IsMaximal] [∀ w, (P w).IsMaximal]
      (C : M.C ≅ N.C) (_hC : C.hom ≫ N.toBase = M.toBase)
      (hi : J.hom ≫ jV = jU ≫ C.hom),
      let xg := U.genericExtensionMorphism Ω'
      let yg := V.genericExtensionMorphism Λ'
      let x₀ := xg ≫ Limits.pullback.snd A f
      let y₀ := yg ≫ Limits.pullback.snd A g
      ∀ (hx : x₀ ≫ f = ξ k Ω') (hy : y₀ ≫ g = ξ k Λ')
        (_hxAlign : fieldFiberExtensionIso k κ Ω' ≪≫ (eqToIso (congrArg fiber hx)).symm =
          ((nonempty_fiber_iso (x₀ ≫ f) (ξ k κ)).some).symm)
        (_hyAlign : fieldFiberExtensionIso k κ Λ' ≪≫ (eqToIso (congrArg fiber hy)).symm =
          ((nonempty_fiber_iso (y₀ ≫ g) (ξ k κ)).some).symm),
      let q := arithmeticFundamentalGroupHom k κ f x
      let r := arithmeticFundamentalGroupHom k κ g y
      let q₀ := arithmeticFundamentalGroupHom k κ f x₀
      let r₀ := arithmeticFundamentalGroupHom k κ g y₀
      let p₀ := arithmeticProPMetabelianProjection p q₀
      let s₀ := arithmeticProPMetabelianProjection p r₀
      ∀ (s : fiber x ≅ fiber x₀) (t : fiber y ≅ fiber y₀)
        (hs : ∀ z, q₀ (continuousConjAut s z) = q z)
        (ht : ∀ z, r₀ (continuousConjAut t z) = r z),
      let eX : OverQuotientEquiv q.toMonoidHom q₀.toMonoidHom := ⟨continuousConjAut s, hs⟩
      let eY : OverQuotientEquiv r.toMonoidHom r₀.toMonoidHom := ⟨continuousConjAut t, ht⟩
      let EX := eX.proPMetabelian p q q₀
      let EY := eY.proPMetabelian p r r₀
      let E₁ := geometricProPMetabelianKernelEquiv k κ X f xg p
      let E₂ := geometricProPMetabelianKernelEquiv k κ Y g yg p
      let τ := boundaryPlaceEquivOfModelIso M N jU jV C J hi
      let proj₁ := ContinuousMonoidHom.quotientMk
        (proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xg)))
      let proj₂ := ContinuousMonoidHom.quotientMk
        (proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber yg)))
      let b₁ := fun v z => TopologicalAbelianization.map proj₁
        (boundaryPlaceInertiaHom M jU hjU hfieldU Q v z)
      let b₂ := fun w z => TopologicalAbelianization.map proj₂
        (boundaryPlaceInertiaHom N jV hjV hfieldV P w z)
      ∀ (K : Type) [Field K] [CharZero K] [Field.FG K] [Algebra K κ] [IsAlgClosure K κ]
        (S : Finset (Projectivization K (K × K))) (_hS : 3 ≤ S.card)
        (W : Type) [Field W] [IsAlgClosed W]
        [Algebra (originalFieldGeometricScheme K κ S).functionField W]
        [IsAlgClosure (originalFieldGeometricScheme K κ S).functionField W]
        (H : Subgroup Gal(κ/k)) (i : Gal(κ/K) →* Gal(κ/k)) (_hi : Function.Injective i)
        (_hcenter : Subgroup.center s₀.toMonoidHom.ker = ⊥)
        (_T : MarkedModelPreimage s₀
          (rationalConfigurationRetainedProjection K κ S W p).toMonoidHom H i)
        (Φ : OverQuotientEquiv (arithmeticProPMetabelianProjection p q).toMonoidHom
          (arithmeticProPMetabelianProjection p r).toMonoidHom),
      let Φ₀ := (EX.symm.trans Φ).trans EY
      let D := (E₁.trans (kernelContinuousMulEquiv Φ₀.val
        p₀.toMonoidHom s₀.toMonoidHom Φ₀.property)).trans E₂.symm
      (∀ v z, metabelianInducedAbelianEquiv D (b₁ v z) = b₂ (τ v) z) →
      proPMetabelianOuterOfSchemeIso k f g I hI x y p = OuterEquiv.mk Φ := by
  intro A U V J iU iV cU cV jU jV ojU ojV hjU hjV hFU hLV hfieldU hfieldV
    aUΩ aVΛ aFΩ aLΛ tκU tκV tU tV tfU tfV clU clV seU seV seF seL
    algU towerUF towerUκ algV towerVL towerVκ Q P maxQ maxP C hC hi
    xg yg x₀ y₀ hx hy hxAlign hyAlign q r q₀ r₀ p₀ s₀ s t hs ht
    eX eY EX EY E₁ E₂ τ proj₁ proj₂ b₁ b₂ K fK czK fgK aK cK S hS
    W fW cW aW clW H i hiLabel hcenter T Φ Φ₀ D hΦ
  obtain ⟨e, ⟨w, hw⟩, hPrimary⟩ := exists_aligned_modelIso_markedPrimary_boundary_parameter
    f g I hI M N jU jV hjU hjV hfieldU hfieldV Q P C hC hi p (by
      intro a hpt
      exact exists_schemeIso_marked_geometric_ambient_comparison
        k κ f g I hI Ω' Λ' xg yg a hpt hx hy hxAlign hyAlign)
  let Ψ := e.proPMetabelian p q₀ r₀
  let D' := (E₁.trans (kernelContinuousMulEquiv Ψ.val
    p₀.toMonoidHom s₀.toMonoidHom Ψ.property)).trans E₂.symm
  have hsame : metabelianInducedAbelianEquiv D = metabelianInducedAbelianEquiv D' := by
    let α := ContinuousMonoidHom.toContinuousMonoidHom (metabelianInducedAbelianEquiv D)
    let β := ContinuousMonoidHom.toContinuousMonoidHom (metabelianInducedAbelianEquiv D')
    have h : α = β := continuousMonoidHom_eq_of_proP_boundary_parameters M jU hjU hfieldU Q hg
      p α β (fun v z => (hΦ v z).trans (hPrimary v z).symm)
    apply ContinuousMulEquiv.ext
    intro a
    exact DFunLike.congr_fun h a
  have hkernel := markedKernelAbelian_eq_of_equal_induced_primary
    p₀.toMonoidHom s₀.toMonoidHom E₁ E₂ Φ₀ Ψ hsame
  have hInner := geometricInnerRelated_of_equal_kernelAbelianization_of_split_target
    K κ S hS W p p₀ s₀ H i hiLabel hcenter T Φ₀ Ψ hkernel
  have he : proPMetabelianOuterOfSchemeIso k f g I hI x₀ y₀ p = OuterEquiv.mk Ψ :=
    proPMetabelianOuterOfSchemeIso_eq_mk k f g I hI x₀ y₀ p hfg e w hw
  have houter : proPMetabelianOuterOfSchemeIso k f g I hI x₀ y₀ p = OuterEquiv.mk Φ₀ :=
    he.trans (((OuterEquiv.mk_eq_mk_iff Φ₀ Ψ).mpr hInner).symm)
  exact proPMetabelianOuterOfSchemeIso_eq_of_repointed k hfg f g I hI p x x₀ y y₀ s t
    hs ht Φ houter

end Aligned

end AnabelianGeometry.WeightFiltration
