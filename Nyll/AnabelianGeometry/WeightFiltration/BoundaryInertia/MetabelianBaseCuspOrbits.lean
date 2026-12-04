/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCuspMarking
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCuspValuationTransport
public import Nyll.AnabelianGeometry.WeightFiltration.MetabelianBaseCoefficientSource
public import Nyll.AnabelianGeometry.CuspidalInertia.CoverCuspOrbitSourceAction
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspOrbitGaloisAction

/-! # The arithmetic orbit action on actual base cusps -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open IsDedekindDomain
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve SchemeTheory NeronModelInfra
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Completion
open ProCGroups.FiniteGeneration ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.CuspidalInertia AnabelianGeometry.GeometricFundamentalGroup
open scoped Pointwise
open KummerTheory

namespace AnabelianGeometry.WeightFiltration

attribute [local instance]
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

attribute [local instance] Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  normalizationInertiaImageAction normalizationCommAlgGaloisAction

variable
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    {C X : Scheme} [IsIntegral C] [IsIntegral X]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : X ⟶ C) [IsOpenImmersion i]
    [IsIntegral (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [IsNormalIntegral (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [IsLocallyNoetherian (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [ConnectedSpace (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [CompactSpace (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [Algebra κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    [IsCurveOver κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    [Algebra.EssFiniteType κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] [IsAlgClosed Ω]
    [Algebra (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    [IsSepClosure (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
    [IsScalarTower κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    (M : CurveModel κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField)
    (Miso : M.C ≅ pullback c (specMap k κ))
    (hMiso : Miso.hom ≫ pullback.snd c (specMap k κ) = M.toBase)
    (j : (pullback (specMap k κ) (i ≫ c) : Scheme) ⟶ M.C) [IsOpenImmersion j]
    [QuasiCompact j] [QuasiSeparated j] (hj : DenseRange j)
    (hfield : algebraMap (pullback (specMap k κ) (i ≫ c) : Scheme).functionField
      (pullback (specMap k κ) (i ≫ c) : Scheme).functionField =
       (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    (hproj : j ≫ Miso.hom ≫ pullback.fst c (specMap k κ) =
      pullback.snd (specMap k κ) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k κ) (i ≫ c))
    (Q : ∀ s : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω))
    [∀ s, (Q s).IsMaximal]
    (p : ℕ) [Fact p.Prime]

local notation "Y" => (pullback (specMap k κ) (i ≫ c) : Scheme)
local notation "ξY" => Scheme.genericExtensionMorphism Y Ω
local notation "u" => pullback.snd (specMap k κ) (i ≫ c)
local notation "Δ" => π₁ᵉᵗ(ξY)
local notation "P" => Δ ⧸ proCResidualCore (FiniteGroupClass.pGroup p) Δ
local notation "Gₘ" => MaxSolvQuot P 2
local notation "q" => arithmeticFundamentalGroupHom k κ (i ≫ c) (ξY ≫ u)
local notation "r" => arithmeticProPMetabelianProjection p q
local notation "e" => geometricProPMetabelianKernelEquiv k κ X (i ≫ c) ξY p
local notation "π" => (ContinuousMonoidHom.quotientMk
  (proCResidualCore (FiniteGroupClass.pGroup p) Δ))
private local instance baseCuspOrbitGeometricTDS : TotallyDisconnectedSpace Gₘ :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop P 2) (topDerivedTop_isClosedInst (G := P) (m := 2))

private local instance baseCuspOrbitKernelTDS : TotallyDisconnectedSpace (r).toMonoidHom.ker :=
  (e).toHomeomorph.totallyDisconnectedSpace

private local instance baseCuspOrbitKernelCompact : CompactSpace (r).toMonoidHom.ker :=
  (e).toHomeomorph.compactSpace

local notation "hG" => proPMetabelian_hasPGroupOpenNormalBasis p Δ
local notation "hP" => HasOpenNormalBasisInClass.of_surjective
  (FiniteGroupClass.pGroup_formation p) hG (ContinuousMonoidHom.toContinuousMonoidHom e)
    (ContinuousMulEquiv.surjective e)

local notation "I" => criterionCuspKernel k κ c i M j hj hfield Q p

local notation "A" => ArithmeticProPMetabelianQuotient p q
local notation "K" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom r)
local notation "m" => MonoidHom.comp (MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv e))
  (ContinuousMonoidHom.toMonoidHom (proPMetabelianMk p Δ))
local notation "β" => arithmeticProPMetabelianMk p q
local notation "q₀" => MonoidHom.comp (ContinuousMonoidHom.toMonoidHom (fundamentalGroupHom u ξY))
  (absoluteGenericGaloisToFundamentalGroup Y Ω)
local notation "b₀" => MonoidHom.comp (ContinuousMonoidHom.toMonoidHom β) q₀

include hj hfield in
omit [Field.FG k] [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [IsNormalIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y]
  [IsCurveOver κ (Y).functionField] [Algebra.EssFiniteType κ (Y).functionField]
  [IsScalarTower κ (Y).functionField Ω] [QuasiCompact j] [QuasiSeparated j] in
/-- A coefficient lift conjugates the actual inertia at a geometric
cusp to that at its coefficient translate, up to a geometric lift. -/
theorem metabelian_marked_cusp_coefficientLift
    (hconst : ξY ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
    (hactual : (ξY ≫ u) ≫ (i ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso ((ξY ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm)
    (σ : Gal(κ/k)) (v w : M.openBoundaryPlaces j)
    (R : v.val.toValuationSubring ≃+* w.val.toValuationSubring)
    (hR : ∀ z : v.val.toValuationSubring, (coefficientBaseChangeIso k κ (i ≫ c)
      σ).hom.functionFieldRingEquivOfIsOpenImmersion (algebraMap v.val.toValuationSubring
        (Y).functionField z) = algebraMap w.val.toValuationSubring (Y).functionField (R z)) :
    ∃ b : A, r b = σ ∧ ∃ t : K,
      (((I v).toSubgroup.map (K).subtype).map (MulAut.conj (t : A)).toMonoidHom).map
        (MulAut.conj b).toMonoidHom = (I w).toSubgroup.map (K).subtype := by
  let θ := (coefficientBaseChangeIso k κ (i ≫ c) σ).hom.functionFieldRingEquivOfIsOpenImmersion
  obtain ⟨a, haθ, b, hb, hcom⟩ := exists_metabelian_baseCoefficientSource k κ (i ≫ c) Ω p
    hconst hactual halign σ
  let F := (Y).functionField
  let v₀ : Place κ F := v.val
  let w₀ : Place κ F := w.val
  have hprime := cuspLift_conj_of_semilinear (κ := κ) (F := F) (Ω := Ω) (E := A)
    b₀ b v₀ w₀ R θ a haθ hR hcom (Q v) (Q w)
  obtain ⟨ρ, hρ⟩ := hprime
  have hgeom :
      (m (absoluteGenericGaloisToFundamentalGroup Y Ω ρ) : A) = b₀ ρ :=
    geometricProPMetabelianKernelEquiv_apply_mk k κ X (i ≫ c) ξY p
      (absoluteGenericGaloisToFundamentalGroup Y Ω ρ)
  have hv : (I v).toSubgroup.map (K).subtype = ((Q v).inertia Gal(Ω/(Y).functionField)).map b₀ :=
    criterion_cuspMark_absoluteImage k κ c i M j hj hfield Q p v
  have hw' : (I w).toSubgroup.map (K).subtype = ((Q w).inertia Gal(Ω/(Y).functionField)).map b₀ :=
    criterion_cuspMark_absoluteImage k κ c i M j hj hfield Q p w
  let t := m (absoluteGenericGaloisToFundamentalGroup Y Ω ρ)
  let cb := (MulAut.conj b).toMonoidHom
  let c₁ := (MulAut.conj (t : A)).toMonoidHom
  let c₂ := (MulAut.conj (b₀ ρ)).toMonoidHom
  let U := (I v).toSubgroup.map (K).subtype
  let V := ((Q v).inertia Gal(Ω/(Y).functionField)).map b₀
  have he : c₁ = c₂ := congrArg (fun a : A => (MulAut.conj a).toMonoidHom) hgeom
  refine ⟨b, hb, t, ?_⟩
  calc
    (U.map c₁).map cb = (V.map c₁).map cb := congrArg (fun J => (J.map c₁).map cb) hv
    _ = (V.map c₂).map cb := congrArg (fun f => (V.map f).map cb) he
    _ = (I w).toSubgroup.map (K).subtype := hρ.trans hw'.symm

include hj hfield hproj hbase hMiso in
/-- The intrinsic arithmetic action on geometric cusp orbits is the
Galois action on the original geometric boundary points. -/
theorem metabelian_marked_exists_baseCuspOrbitEquiv
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (hconst : ξY ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
    (hactual : (ξY ≫ u) ≫ (i ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso ((ξY ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm)
    (hr : Function.Surjective r) :
    let J := fun s : M.openBoundaryPlaces j => (I s).toSubgroup
    let L := arithmeticCuspLifts K (fun s => (J s).map (K).subtype)
    let hL := metabelian_marked_cuspLifts_conj k κ c i M Miso hMiso j hj hfield
      hproj hbase Q p hthree hconst hactual halign
    let : MulAction A L := arithmeticCuspLiftAction K _ hL
    let : MulAction Gal(κ/k) (MulAction.orbitRel.Quotient K L) :=
      cuspOrbitGaloisAction (r).toMonoidHom hr
    let B := FiniteField.GeometricBoundaryPoint k κ c i
    let : MulAction Gal(κ/k) B := FiniteField.geometricBoundaryAction k κ c i
    let hrange := marked_model_range_eq_coefficient_preimage (specMap k κ) c i Miso j
      ((congrArg (j ≫ ·) hMiso).trans hbase) hproj
    let Jb := FiniteField.geometricBoundaryPointEquiv_openBoundaryPlaces c M Miso hMiso i j hrange
    ∃ E : MulAction.orbitRel.Quotient K L ≃ B,
      (∀ x : B, E.symm x = Quotient.mk (MulAction.orbitRel K L)
        (arithmeticCuspMark K J (Jb x))) ∧
      ∀ (σ : Gal(κ/k)) z, E (σ • z) = σ • E z := by
  intro J L hL act gal B actB hrange Jb
  have hsep : Function.Injective fun s => (J s).map (TopologicalAbelianization.mk K) :=
    criterion_cuspKernel_abelianization_injective k κ c i M j hj hfield Q p hthree
  have hnorm (s : M.openBoundaryPlaces j) : Subgroup.normalizer (J s : Set K) = J s :=
    (criterion_cusp_conditions k κ c i M Miso hMiso j hj hfield hproj hbase Q p
      hthree hconst hactual halign s).2
  let E := Jb.trans (Equiv.ofBijective
    (fun s => Quotient.mk (MulAction.orbitRel K L) (arithmeticCuspMark K J s))
    (arithmeticCuspMark_geometricOrbits_bijective K J hL hsep hnorm))
  refine ⟨E.symm, fun _ => rfl, ?_⟩
  apply cuspOrbitLabelEquiv_galois (r).toMonoidHom hr E
    (fun x => arithmeticCuspMark K J (Jb x)) (fun _ => rfl)
  intro σ x
  obtain ⟨R, hR⟩ :=
    marked_cusp_coefficient_valuationRingEquiv k κ c i M Miso hMiso j hj hfield hproj hbase σ x
  obtain ⟨b, hb, a, ha⟩ := metabelian_marked_cusp_coefficientLift
    k κ c i M j hj hfield Q p hconst hactual halign σ (Jb x) (Jb (σ • x)) R hR
  exact ⟨b, hb, a, Subtype.ext ha⟩

end AnabelianGeometry.WeightFiltration
