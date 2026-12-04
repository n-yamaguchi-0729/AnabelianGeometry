/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedSectionOpenPoints
public import Nyll.AnabelianGeometry.FiniteField.PointSections.InteriorSectionCriterion
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionTransport
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PerfectOpenCoverModel
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Interior sections preserved by the original marked mixed isomorphism

The actual uncompactified section-cover rational points are compared using
open H¹ and its first-Frobenius boundary trace. The compactifications used
for that calculation are the original normalization compactifications,
whose smoothness and geometric integrality are supplied by their geometry.
The finite open-neighborhood criterion then detects the original interior
first-cover point families, using the same marked isomorphism throughout.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open AlgebraicGeometry CategoryTheory Limits AlgebraicCurve
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Cohomology
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open NeronModelInfra

namespace AnabelianGeometry.FiniteField


attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

private local instance modelNormal
    {k : Type uGeom} {F : Type uField₁} [Field k] [Field F] [Algebra k F] (M : CurveModel k F) :
    IsNormalIntegral M.C := by
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of k), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  exact IsNormalIntegral.of_stalks M.C
    (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase z).2)

private local instance modelLocallyNoetherian
    {k : Type uGeom} {F : Type uField₁} [Field k] [Field F] [Algebra k F] (M : CurveModel k F) :
    IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase

variable (k L : Type uGeom) [Field k] [Finite k] [Field L] [IsAlgClosed L]
  [Algebra k L] [IsAlgClosure k L] [IsSepClosure k L]
  {F₁ : Type uField₁} {F₂ : Type uField₂} [Field F₁] [Field F₂] [Algebra k F₁] [Algebra k F₂]
  (M₁ : CurveModel k F₁) (M₂ : CurveModel k F₂)
  {U₁ U₂ : Scheme.{uGeom}}
  [IsIntegral U₁] [IsNormalIntegral U₁] [IsLocallyNoetherian U₁]
  [IsAffine U₁] [QuasiSeparatedSpace U₁]
  [IsIntegral U₂] [IsNormalIntegral U₂] [IsLocallyNoetherian U₂]
  [IsAffine U₂] [QuasiSeparatedSpace U₂]
  (j₁ : U₁ ⟶ M₁.C) (j₂ : U₂ ⟶ M₂.C)
  [IsOpenImmersion j₁] [QuasiCompact j₁] [QuasiSeparated j₁]
  [IsOpenImmersion j₂] [QuasiCompact j₂] [QuasiSeparated j₂]
  {Ω₁ Ω₂ : Type uGeom} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂]
  [Algebra k U₁.functionField] [Algebra k U₂.functionField]
  [Algebra k Ω₁] [Algebra L Ω₁] [IsScalarTower k L Ω₁]
  [Algebra k Ω₂] [Algebra L Ω₂] [IsScalarTower k L Ω₂]
  [IsScalarTower k U₁.functionField Ω₁] [IsScalarTower k U₂.functionField Ω₂]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k L))
local notation "f₁" => (j₁ ≫ M₁.toBase)
local notation "f₂" => (j₂ ≫ M₂.toBase)
local notation "g₁" => U₁.genericExtensionMorphism Ω₁
local notation "g₂" => U₂.genericExtensionMorphism Ω₂
local notation "π₁" => arithmeticFundamentalGroupHom k L f₁ g₁
local notation "π₂" => arithmeticFundamentalGroupHom k L f₂ g₂


private def openNeighborhoodPointComparison
    (x₁ : Spec (.of Ω₁) ⟶ U₁) (x₂ : Spec (.of Ω₂) ⟶ U₂)
    (sigma : Set ℕ) : Prop :=
    let πX := arithmeticFundamentalGroupHom k L (j₁ ≫ M₁.toBase) (x₁)
    let πY := arithmeticFundamentalGroupHom k L (j₂ ≫ M₂.toBase) (x₂)
    let _compactKerX : CompactSpace πX.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πX
    let _compactKerY : CompactSpace πY.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πY
    ∀ (e : ArithmeticQuotient sigma πX.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma πY.toMonoidHom.ker)
      (he : ∀ g, arithmeticProjection sigma πY (e g) = arithmeticProjection sigma πX g)
      (s : (L ≃ₐ[k] L) →* ArithmeticFirstQuotient πX.toMonoidHom.ker)
      (_hs : ∀ γ, arithmeticFirstProjection πX (s γ) = γ)
      (H : OpenSubgroup (ArithmeticFirstQuotient πX.toMonoidHom.ker))
      (_hH : s.range ≤ H.toSubgroup),
      let HY := transportFirstOpenSubgroup sigma πX πY e he H
      let AX := openSubgroupCover (fiber (x₁))
        (firstCoverArithmeticSubgroup πX.toMonoidHom.ker H)
      let AY := openSubgroupCover (fiber (x₂))
        (firstCoverArithmeticSubgroup πY.toMonoidHom.ker HY)
      ∀ {CX CY : Scheme.{uGeom}} (cX : CX ⟶ Spec (.of k)) (cY : CY ⟶ Spec (.of k))
        [IsProper cX] [SmoothOfRelativeDimension 1 cX] [GeometricallyIntegral cX]
        [IsProper cY] [SmoothOfRelativeDimension 1 cY] [GeometricallyIntegral cY]
        (iX : AX.left ⟶ CX) (iY : AY.left ⟶ CY)
        [IsOpenImmersion iX] [IsOpenImmersion iY]
        (_hiX : iX ≫ cX = AX.hom ≫ (j₁ ≫ M₁.toBase)) (_hiY : iY ≫ cY = AY.hom ≫ (j₂ ≫ M₂.toBase)),
        Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) (AX.hom ≫ (j₁ ≫ M₁.toBase))) ↔
          Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) (AY.hom ≫ (j₂ ≫ M₂.toBase)))

variable
  [ConnectedSpace ↑(pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (j₁ ≫ M₁.toBase))]
  [ConnectedSpace ↑(pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (j₂ ≫ M₂.toBase))]
  (xi₁ : Spec (.of Ω₁) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (j₁ ≫ M₁.toBase))
  (xi₂ : Spec (.of Ω₂) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (j₂ ≫ M₂.toBase))
  (h₁X : xi₁ ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k L))) (j₁ ≫ M₁.toBase) =
    U₁.genericExtensionMorphism Ω₁)
  (h₁L : xi₁ ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k L))) (j₁ ≫ M₁.toBase) =
    Spec.map (CommRingCat.ofHom (algebraMap L Ω₁)))
  (h₂X : xi₂ ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k L))) (j₂ ≫ M₂.toBase) =
    U₂.genericExtensionMorphism Ω₂)
  (h₂L : xi₂ ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k L))) (j₂ ≫ M₂.toBase) =
    Spec.map (CommRingCat.ofHom (algebraMap L Ω₂)))
  (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)
  (e : ArithmeticQuotient sigma
    (arithmeticFundamentalGroupHom k L (j₁ ≫ M₁.toBase)
      (U₁.genericExtensionMorphism Ω₁)).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k L (j₂ ≫ M₂.toBase)
        (U₂.genericExtensionMorphism Ω₂)).toMonoidHom.ker)
  (he : ∀ x, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k L (j₂ ≫ M₂.toBase)
        (U₂.genericExtensionMorphism Ω₂)) (e x) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k L (j₁ ≫ M₁.toBase)
        (U₁.genericExtensionMorphism Ω₁)) x)
  (s : ArithmeticSection
    (arithmeticFirstProjection (arithmeticFundamentalGroupHom k L (j₁ ≫ M₁.toBase)
      (U₁.genericExtensionMorphism Ω₁))) (⊤ : OpenSubgroup Gal(L/k)))

local notation "e₁" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "he₁" => firstEquivOfMarked_over_base sigma π₁ π₂ e he
local notation "t" => ArithmeticSection.transport e₁ he₁ s
local notation "ρ₁" => arithmeticFirstMk (MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (arithmeticFundamentalGroupHom k L f₁ g₁)))
local notation "ρ₂" => arithmeticFirstMk (MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (arithmeticFundamentalGroupHom k L f₂ g₂)))

omit [Algebra k U₁.functionField] [Algebra k U₂.functionField]
  [IsScalarTower k U₁.functionField Ω₁] [IsScalarTower k U₂.functionField Ω₂] in
include h₁X h₁L h₂X h₂L hpSigma hpq in
private theorem corresponding_openNeighborhood_rationalPoints_iff (H : s.Neighborhood) :
    Nonempty (SchemeHomOver (𝟙 (Spec (.of k)))
      ((s.openCoverDiagram f₁ g₁ ρ₁).obj H).hom) ↔
    Nonempty (SchemeHomOver (𝟙 (Spec (.of k)))
      (((t).openCoverDiagram f₂ g₂ ρ₂).obj
        (s.transportNeighborhood e₁ he₁ H)).hom) := by
  let s₀ := s.hom.toMonoidHom.comp (Subgroup.topEquiv :
    (⊤ : Subgroup Gal(L/k)) ≃* Gal(L/k)).symm.toMonoidHom
  have hs₀ (γ : Gal(L/k)) : arithmeticFirstProjection π₁ (s₀ γ) = γ :=
    s.over ⟨γ, by trivial⟩
  have hH : s₀.range ≤ H.val.toSubgroup := by
    rintro x ⟨γ, rfl⟩
    exact H.property ⟨⟨γ, by trivial⟩, rfl⟩
  let H₂ := s.transportNeighborhood e₁ he₁ H
  let W₁ := (s.coverDiagram (fiber g₁) ρ₁).obj H
  let W₂ := ((t).coverDiagram (fiber g₂) ρ₂).obj H₂
  let s₂ := (e₁).toMulEquiv.toMonoidHom.comp s₀
  have hs₂ (γ : Gal(L/k)) : arithmeticFirstProjection π₂ (s₂ γ) = γ :=
    (he₁ (s₀ γ)).trans (hs₀ γ)
  have hH₂ : s₂.range ≤ H₂.val.toSubgroup := by
    rintro x ⟨γ, rfl⟩
    exact H₂.property ⟨⟨γ, by trivial⟩, rfl⟩
  have hc₁ := h₁X ▸ connectedSpace_firstSectionCover k L U₁ f₁ xi₁
  have hc₂ := h₂X ▸ connectedSpace_firstSectionCover k L U₂ f₂ xi₂
  have : ConnectedSpace ↑(pullback b (W₁.hom ≫ f₁)) := hc₁ H.val s₀ hs₀ hH
  have : ConnectedSpace ↑(pullback b (W₂.hom ≫ f₂)) := hc₂ H₂.val s₂ hs₂ hH₂
  let c₁ := (connectedCoverGenericComposite W₁ ≫ j₁).fromNormalization ≫ M₁.toBase
  let c₂ := (connectedCoverGenericComposite W₂ ≫ j₂).fromNormalization ≫ M₂.toBase
  have hproper₁ : IsProper c₁ := connectedCoverCompactification_isProper j₁ W₁ M₁.toBase
  have hproper₂ : IsProper c₂ := connectedCoverCompactification_isProper j₂ W₂ M₂.toBase
  have hsmooth₁ : SmoothOfRelativeDimension 1 c₁ :=
    connectedCoverCompactification_smooth_of_perfectField M₁ j₁ W₁
  have hsmooth₂ : SmoothOfRelativeDimension 1 c₂ :=
    connectedCoverCompactification_smooth_of_perfectField M₂ j₂ W₂
  have hgeom₁ : GeometricallyIntegral c₁ :=
    connectedCoverCompactification_geometricallyIntegral_of_perfectField (L := L) M₁ j₁ W₁
  have hgeom₂ : GeometricallyIntegral c₂ :=
    connectedCoverCompactification_geometricallyIntegral_of_perfectField (L := L) M₂ j₂ W₂
  let i₁ := connectedCoverCompactificationInclusion j₁ W₁
  let i₂ := connectedCoverCompactificationInclusion j₂ W₂
  have hopen₁ : IsOpenImmersion i₁ := connectedCoverCompactificationInclusion_isOpenImmersion j₁ W₁
  have hopen₂ : IsOpenImmersion i₂ := connectedCoverCompactificationInclusion_isOpenImmersion j₂ W₂
  have hi₁ : i₁ ≫ c₁ = W₁.hom ≫ f₁ := by
    change i₁ ≫ (connectedCoverGenericComposite W₁ ≫ j₁).fromNormalization ≫ M₁.toBase = _
    rw [← Category.assoc, connectedCoverCompactificationInclusion_comp, Category.assoc]
  have hi₂ : i₂ ≫ c₂ = W₂.hom ≫ f₂ := by
    change i₂ ≫ (connectedCoverGenericComposite W₂ ≫ j₂).fromNormalization ≫ M₂.toBase = _
    rw [← Category.assoc, connectedCoverCompactificationInclusion_comp, Category.assoc]
  have hraw : openNeighborhoodPointComparison k L M₁ M₂ j₁ j₂
      (xi₁ ≫ pullback.snd b f₁) (xi₂ ≫ pullback.snd b f₂) sigma :=
    nonempty_markedSectionCover_openPoints_iff
      k L f₁ f₂ xi₁ xi₂ h₁X h₁L h₂X h₂L sigma p hpSigma q hpq
  have hpoints : openNeighborhoodPointComparison k L M₁ M₂ j₁ j₂ g₁ g₂ sigma :=
    (congrArg₂ (fun x₁ x₂ => openNeighborhoodPointComparison k L M₁ M₂ j₁ j₂ x₁ x₂ sigma)
      h₁X h₂X).mp hraw
  exact @hpoints e he s₀ hs₀ H.val hH _ _ c₁ c₂
    hproper₁ hsmooth₁ hgeom₁ hproper₂ hsmooth₂ hgeom₂ i₁ i₂ hopen₁ hopen₂ hi₁ hi₂

include h₁X h₁L h₂X h₂L hpSigma hpq in
/-- The same marked mixed isomorphism preserves interior geometricity of
actual full arithmetic sections of the entire first quotient. The original
open-neighborhood points and their compactifications are constructed, and
no interior-family classification or point correspondence is assumed. -/
theorem isInteriorGeometric_transport_iff_of_markedSigma
    (hbase₁ : U₁.fromSpecStalk (genericPoint U₁) ≫ f₁ =
      Spec.map (CommRingCat.ofHom (algebraMap k U₁.functionField)))
    (hbase₂ : U₂.fromSpecStalk (genericPoint U₂) ≫ f₂ =
      Spec.map (CommRingCat.ofHom (algebraMap k U₂.functionField))) :
    s.IsInteriorGeometric j₁ Ω₁ ρ₁ ↔ (t).IsInteriorGeometric j₂ Ω₂ ρ₂ := by
  have : TotallyDisconnectedSpace (ArithmeticFirstQuotient (π₁).toMonoidHom.ker) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (arithmeticFirstKernel (π₁).toMonoidHom.ker)
      (arithmeticFirstKernel_isClosed (π₁).toMonoidHom.ker)
  have : TotallyDisconnectedSpace (ArithmeticFirstQuotient (π₂).toMonoidHom.ker) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (arithmeticFirstKernel (π₂).toMonoidHom.ker)
      (arithmeticFirstKernel_isClosed (π₂).toMonoidHom.ker)
  rw [s.isInteriorGeometric_iff_openNeighborhood_rationalPoints M₁.toBase j₁ L Ω₁ hbase₁ ρ₁
      (fun _ => rfl),
    (t).isInteriorGeometric_iff_openNeighborhood_rationalPoints M₂.toBase j₂ L Ω₂ hbase₂ ρ₂
      (fun _ => rfl)]
  have hpoints := corresponding_openNeighborhood_rationalPoints_iff
    k L M₁ M₂ j₁ j₂ xi₁ xi₂ h₁X h₁L h₂X h₂L sigma p hpSigma q hpq e he s
  constructor
  · intro hs H₂
    obtain ⟨H, rfl⟩ := s.transportNeighborhood_surjective e₁ he₁ H₂
    exact (hpoints H).mp (hs H)
  · intro ht H
    exact (hpoints H).mpr (ht (s.transportNeighborhood e₁ he₁ H))

end AnabelianGeometry.FiniteField
