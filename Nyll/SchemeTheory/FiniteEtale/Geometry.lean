/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.RingHom.Smooth
public import StacksFrontier.AlgebraicGeometry.FiniteEtaleColimits.CoequalizerBaseChange
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.EtaleFundamental.GaloisCategoryAxioms
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.OverField
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteOverFieldStalks
public import StacksFrontier.AlgebraicGeometry.Scheme.SectionsAlgebraOverBase
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.Topology.Connected.CardComponents
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Nyll.SchemeTheory.FiniteEtale.Basic
import StacksFrontier.AlgebraicGeometry.Limits.SmallDominantIndex
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Geometric infrastructure for finite étale schemes

This module contains the scheme-theoretic and over-field results used by the
finite étale category, independently of fundamental groups and Galois objects.
-/

@[expose] public section

universe u

noncomputable section


open CategoryTheory Limits


namespace AlgebraicGeometry

namespace FiniteEtale

variable (X : Scheme.{u})

lemma finite_of_isEtale_of_isAffineHom (X : Scheme.{u}) {Ω : Type u} [Field Ω]
    (f : X ⟶ Spec (.of Ω)) [Etale f] [IsAffineHom f] :
    Finite X := by
  have : IsAffine X := isAffine_of_isAffineHom f
  have : IsFinite f := isFinite_of_isAffine_of_etale_over_field Ω f
  exact finite_of_isFinite_over_field Ω f

instance {Ω : Type u} [Field Ω] (X : FiniteEtale (Spec (.of Ω))) : Fintype X.left := by
  have : IsFinite X.hom := X.prop.toIsFinite
  have : Finite X.left := finite_of_isFinite_over_field Ω X.hom
  exact Fintype.ofFinite X.left

/-- Take the finite set of points of a finite etale scheme over a field. -/
def forgetScheme (Ω : Type u) [Field Ω] : FiniteEtale (Spec (.of Ω)) ⥤ FintypeCat.{u} :=
  ObjectProperty.lift Finite
    ((equivStacks (Spec (.of Ω))).functor ⋙ finiteEtaleOverForget (Spec (.of Ω)) ⋙
      Scheme.forgetToTop ⋙ CategoryTheory.forget TopCat)
    (fun A ↦ inferInstanceAs (Finite A.left))

variable (Ω : Type u) [Field Ω]

instance {ι : Type u} [Finite ι] (R : Type u) [CommRing R] :
    IsFiniteEtale (Spec.map <| CommRingCat.ofHom <| algebraMap R (ι → R)) := by
  let B := CommAlgCat.FiniteEtale.of R (ι → R)
  exact IsFiniteEtale.of_stacks ((finiteEtaleSpecPoint R).obj (Opposite.op B)).prop

instance (X : Scheme.{u}) (R : Type u) [CommRing R] [X.Over (Spec (.of R))] (U : X.Opens) :
    Algebra R Γ(X, U) :=
  ((X ↘ Spec (.of R)).sectionsRingMap U).hom.toAlgebra

lemma appLE_comp_algebraMap {X Y : Scheme.{u}} (f : X ⟶ Y) (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [f.IsOver (Spec (.of R))]
    (U : Y.Opens) (V : X.Opens) (hUV : V ≤ f ⁻¹ᵁ U) :
    (f.appLE U V hUV).hom.comp (algebraMap R Γ(Y, U)) = algebraMap R Γ(X, V) := by
  have hover : f ≫ (Y ↘ Spec (.of R)) = X ↘ Spec (.of R) := HomIsOver.comp_over
  have h := f.sectionsRingMap_comp (Y ↘ Spec (.of R)) hUV
  rw [hover] at h
  exact congrArg (fun g : CommRingCat.of R ⟶ Γ(X, V) ↦ g.hom) h

instance (X : Scheme.{u}) (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    [Etale (X ↘ Spec (.of R))] [IsAffineHom (X ↘ Spec (.of R))] :
    Algebra.Etale R Γ(X, ⊤) := by
  rw [← RingHom.etale_algebraMap, RingHom.algebraMap_toAlgebra]
  let f : X ⟶ Spec (.of R) := X ↘ Spec (.of R)
  have : IsAffine X := isAffine_of_isAffineHom f
  have hApp : f.appTop = f.appLE ⊤ ⊤ le_rfl := Scheme.Hom.app_eq_appLE f
  change ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ ⊤ le_rfl).hom.Etale
  rw [← hApp]
  have h : f.appTop.hom.Etale := HasRingHomProperty.appTop @Etale (f := f) inferInstance
  exact RingHom.Etale.respectsIso.right f.appTop.hom
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm h

instance (X : Scheme.{u}) (R : Type u) [Field R] [X.Over (Spec (.of R))]
    [Etale (X ↘ Spec (.of R))] [IsAffineHom (X ↘ Spec (.of R))] :
    Module.Finite R Γ(X, ⊤) := by
  let f : X ⟶ Spec (.of R) := X ↘ Spec (.of R)
  have : IsAffine X := isAffine_of_isAffineHom f
  have : IsFinite f := isFinite_of_isAffine_of_etale_over_field R f
  apply RingHom.finite_algebraMap.mp
  change ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ ⊤ le_rfl).hom.Finite
  erw [f.appLE_eq_app]
  exact finite_globalSections_of_isFinite_over_field R f

@[simp]
lemma appTop_left_comp_algebraMap {X Y : FiniteEtale (Spec <| .of Ω)} (f : X ⟶ Y) :
    f.left.appTop.hom.comp (algebraMap Ω Γ(Y.left, ⊤)) = algebraMap Ω Γ(X.left, ⊤) := by
  let : f.left.IsOver (Spec (.of Ω)) := ⟨MorphismProperty.Over.w f⟩
  rw [show f.left.appTop = f.left.appLE ⊤ ⊤ le_rfl from Scheme.Hom.app_eq_appLE f.left]
  exact appLE_comp_algebraMap f.left Ω ⊤ ⊤ le_rfl

@[simp]
lemma appTop_left_algebraMap {X Y : FiniteEtale (Spec <| .of Ω)} (f : X ⟶ Y) (x : Ω) :
    f.left.appTop.hom (algebraMap Ω Γ(Y.left, ⊤) x) = algebraMap Ω Γ(X.left, ⊤) x := by
  change (f.left.appTop.hom.comp (algebraMap Ω Γ(Y.left, ⊤))) x = _
  rw [appTop_left_comp_algebraMap Ω f]

instance {S : Scheme.{u}} (X : FiniteEtale S) : IsFiniteEtale (X.left ↘ S) :=
  inferInstanceAs (IsFiniteEtale X.hom)

/-- Reindex the canonical decomposition of an étale algebra by an equivalent point type. -/
def etaleFunctionsAlgEquiv (K A : Type u) [Field K] [CommRing A] [Algebra K A]
    [Algebra.Etale K A] [IsSepClosed K] {ι : Type u} (e : ι ≃ PrimeSpectrum A) :
    A ≃ₐ[K] (ι → K) :=
  (Algebra.FormallyEtale.equivPiOfIsSepClosed K A).trans
    (AlgEquiv.piCongrLeft K (fun _ : ι ↦ K) e.symm)

/-- A finite etale scheme over a separably closed field is the spectrum of the ring of functions
on its points. -/
def _root_.AlgebraicGeometry.IsFiniteEtale.isoSpecFun [IsSepClosed Ω] (X : Scheme.{u})
    [X.Over (Spec (.of Ω))] [IsFiniteEtale (X ↘ Spec (.of Ω))] :
    X ≅ Spec (.of <| X → Ω) :=
  have : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of Ω))
  let e : X ≃ PrimeSpectrum Γ(X, ⊤) := X.isoSpec.schemeIsoToHomeo.toEquiv
  let o : Γ(X, ⊤) ≃ₐ[Ω] (X → Ω) := etaleFunctionsAlgEquiv Ω Γ(X, ⊤) e
  X.isoSpec ≪≫ Scheme.Spec.mapIso o.toRingEquiv.toCommRingCatIso.symm.op

/-- The canonical affine presentation recovers the structure map from the scalar map. -/
private lemma isoSpec_hom_comp_specMap_algebraMap
    {R : Type u} [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [IsAffine X] :
    X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, ⊤))) =
      X ↘ Spec (.of R) := by
  have hApp : (X ↘ Spec (.of R)).appTop =
      (X ↘ Spec (.of R)).appLE ⊤ ⊤ le_rfl :=
    Scheme.Hom.app_eq_appLE (X ↘ Spec (.of R))
  change X.isoSpec.hom ≫ Spec.map
      ((Scheme.ΓSpecIso (.of R)).inv ≫
        (X ↘ Spec (.of R)).appLE ⊤ ⊤ le_rfl) = X ↘ Spec (.of R)
  rw [← hApp, Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality,
    Category.assoc, ← Scheme.isoSpec_Spec_inv, Iso.hom_inv_id, Category.comp_id]

/-- An algebra equivalence on affine global sections gives a morphism over the base ring. -/
/- Nyll-local helper by Naganori Yamaguchi (assisted by OpenAI Codex):
transports the preceding scalar-map computation through an algebra equivalence. -/
private lemma isoSpec_hom_comp_specMap_algEquiv
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] [IsAffine X]
    (e : Γ(X, ⊤) ≃ₐ[R] A) :
    X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) = X ↘ Spec (.of R) := by
  have hScalar : CommRingCat.ofHom (algebraMap R A) ≫
      CommRingCat.ofHom e.symm.toRingEquiv.toRingHom =
        CommRingCat.ofHom (algebraMap R Γ(X, ⊤)) :=
    congrArg CommRingCat.ofHom (AlgHom.comp_algebraMap e.symm.toAlgHom)
  rw [← Spec.map_comp, hScalar]
  exact isoSpec_hom_comp_specMap_algebraMap X

@[reassoc (attr := simp)]
lemma _root_.AlgebraicGeometry.IsFiniteEtale.isoSpecFun_hom_SpecMap [IsSepClosed Ω]
    (X : Scheme.{u}) [X.Over (Spec (.of Ω))] [IsFiniteEtale (X ↘ Spec (.of Ω))] :
    (IsFiniteEtale.isoSpecFun Ω X).hom ≫
      Spec.map (CommRingCat.ofHom <| algebraMap Ω (X → Ω)) = X ↘ Spec (.of Ω) := by
  have hAffine : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of Ω))
  let e : Γ(X, ⊤) ≃ₐ[Ω] (X → Ω) :=
    etaleFunctionsAlgEquiv Ω Γ(X, ⊤) X.isoSpec.schemeIsoToHomeo.toEquiv
  simpa only [e, IsFiniteEtale.isoSpecFun, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom,
    Scheme.Spec_map, Quiver.Hom.unop_op, Iso.symm_hom, RingEquiv.toCommRingCatIso_inv,
    AlgEquiv.symm_toRingEquiv, RingEquiv.toRingHom_eq_coe, Category.assoc] using
    isoSpec_hom_comp_specMap_algEquiv X e

instance (priority := 900) [IsAffine X] (Y : FiniteEtale X) : IsAffine Y.left := by
  exact isAffine_of_isAffineHom (show Y.left ⟶ X from Y.hom)

instance [IsSepClosed Ω] : (forgetScheme Ω).IsEquivalence := by
  let : (finiteEtaleSpecPoint Ω).IsEquivalence := finiteEtaleSpecPoint_isEquivalence Ω
  let E := finiteEtaleSpecPoint Ω ⋙ (equivStacks (Spec (.of Ω))).inverse
  let : E.IsEquivalence := inferInstance
  let : (CommAlgCat.FiniteEtale.finiteSpec Ω).IsEquivalence :=
    (CommAlgCat.FiniteEtale.equivOfIsSepClosed Ω).isEquivalence_functor
  let e : CommAlgCat.FiniteEtale.finiteSpec Ω ≅ E ⋙ forgetScheme Ω :=
    NatIso.ofComponents
      (fun A ↦ FintypeCat.equivEquivIso (Equiv.refl (PrimeSpectrum A.unop.obj)))
      (by
        intro A B f
        ext p
        rfl)
  let : (E ⋙ forgetScheme Ω).IsEquivalence := Functor.isEquivalence_of_iso e
  exact Functor.isEquivalence_of_comp_left E (forgetScheme Ω)

/-- The equivalence between finite étale schemes over a separably closed field and finite sets. -/
def equivFintypeCat [IsSepClosed Ω] : FiniteEtale (Spec (.of Ω)) ≌ FintypeCat.{u} :=
  (forgetScheme Ω).asEquivalence

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)
variable {X}

/-- A connected component is an open subscheme when the component space is finite. -/
def _root_.AlgebraicGeometry.Scheme.connCompOpen {X : Scheme.{u}}
    [Finite (_root_.ConnectedComponents X)]
    (i : _root_.ConnectedComponents X) : X.Opens :=
  TopologicalSpace.Opens.comap ⟨ConnectedComponents.mk, ConnectedComponents.continuous_coe⟩
    ⟨{i}, isOpen_discrete {i}⟩

/-- The open cover by connected components of a scheme with finitely many connected components. -/
def _root_.AlgebraicGeometry.Scheme.connectedComponents (X : Scheme.{u})
      [Finite (_root_.ConnectedComponents X)] :
    X.OpenCover :=
  X.openCoverOfIsOpenCover (fun i ↦ X.connCompOpen i) (by
    refine TopologicalSpace.IsOpenCover.mk (le_antisymm le_top ?_)
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨ConnectedComponents.mk x, rfl⟩)

instance {X : Scheme.{u}} [Finite (_root_.ConnectedComponents X)]
    (i : _root_.ConnectedComponents X) :
    ConnectedSpace (X.connectedComponents.X i) := by
  refine Quotient.inductionOn i fun x ↦ ?_
  change ConnectedSpace ↥(ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
  erw [connectedComponents_preimage_singleton]
  exact
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := x))

instance {X : Scheme.{u}} [Finite (_root_.ConnectedComponents X)]
    (i : _root_.ConnectedComponents X) :
    IsClosedImmersion (X.connectedComponents.f i) := by
  change IsClosedImmersion (X.connCompOpen i).ι
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  rw [Scheme.Opens.range_ι]
  exact ((isClopen_discrete {i}).preimage ConnectedComponents.continuous_coe).isClosed

lemma _root_.AlgebraicGeometry.IsFiniteEtale.isIso_of_isIso_snd {X Y Z : Scheme.{u}} (f : X ⟶ Z)
    (g : Y ⟶ Z) [IsFiniteEtale f] [PreconnectedSpace Z] [Nonempty Y]
    [IsIso (pullback.snd f g)] : IsIso f := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  let U : Set Z := {z | f.finrank z = 1}
  have hU : IsClopen U := f.isLocallyConstant_finrank.isClopen_fiber 1
  have hy : f.finrank (g y) = 1 :=
    (Scheme.Hom.finrank_pullback_snd f g y).symm.trans
      (congrFun (Scheme.Hom.finrank_eq_one_of_isIso (pullback.snd f g)) y)
  have hcover : U = Set.univ := hU.eq_univ ⟨g y, hy⟩
  apply (Scheme.Hom.isIso_iff_finrank_eq f).mpr
  funext z
  change z ∈ U
  exact hcover.symm ▸ Set.mem_univ z

instance {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [IsFiniteEtale g] :
    IsFiniteEtale (pullback.fst f g) :=
  IsFiniteEtale.of_stacks (MorphismProperty.of_isPullback (P := finiteEtale)
    (IsPullback.of_hasPullback f g).flip (IsFiniteEtale.stacks (f := g)))

instance {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [IsFiniteEtale f] :
    IsFiniteEtale (pullback.snd f g) :=
  IsFiniteEtale.of_stacks (MorphismProperty.of_isPullback (P := finiteEtale)
    (IsPullback.of_hasPullback f g) (IsFiniteEtale.stacks (f := f)))

instance _root_.AlgebraicGeometry.IsFiniteEtale.surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [PreconnectedSpace Y] [Nonempty X] [IsFiniteEtale f] :
    Surjective f := by
  exact ⟨Set.range_eq_univ.mp (IsClopen.eq_univ
    ⟨f.isClosedMap.isClosed_range, f.isOpenMap.isOpen_range⟩ (Set.range_nonempty _))⟩

lemma _root_.AlgebraicGeometry.IsFiniteEtale.isIso_of_isIso_snd' {X Y Z : Scheme.{u}} (f : X ⟶ Z)
    (g : Y ⟶ Z) [IsFiniteEtale f]
    [Finite (_root_.ConnectedComponents Z)]
    [∀ i : _root_.ConnectedComponents Z, Nonempty ↑(Limits.pullback g
      (Z.connectedComponents.f i))]
    [IsIso (pullback.snd f g)] : IsIso f := by
  apply (Scheme.Hom.isIso_iff_finrank_eq f).mpr
  funext z
  let i : _root_.ConnectedComponents Z := .mk z
  let c := Z.connectedComponents.f i
  obtain ⟨q⟩ := (inferInstance : Nonempty ↑(Limits.pullback g c))
  let y : Y := pullback.fst g c q
  let w : Z.connectedComponents.X i := pullback.snd g c q
  have hyw : g y = c w := by
    exact congrArg (fun h : Limits.pullback g c ⟶ Z ↦ h q) (pullback.condition (f := g) (g := c))
  have hw : c w ∈ connectedComponent z := by
    rw [← connectedComponents_preimage_singleton]
    exact (show ConnectedComponents.mk (c w) = i from w.property)
  have hy : g y ∈ connectedComponent z := hyw.symm ▸ hw
  have hlocal : f.finrank z = f.finrank (g y) :=
    f.isLocallyConstant_finrank.apply_eq_of_isPreconnected
    (isConnected_connectedComponent (x := z)).isPreconnected mem_connectedComponent hy
  have hr : f.finrank (g y) = 1 :=
    (Scheme.Hom.finrank_pullback_snd f g y).symm.trans
      (congrFun (Scheme.Hom.finrank_eq_one_of_isIso (pullback.snd f g)) y)
  exact hlocal.trans hr

lemma isIso_of_isIso_left {A B : FiniteEtale X} (f : A ⟶ B) [IsIso f.left] : IsIso f := by
  let e : A ≅ B := MorphismProperty.Over.isoMk (asIso f.left) (MorphismProperty.Over.w f)
  have he : e.hom = f := MorphismProperty.Over.Hom.ext rfl
  exact he ▸ e.isIso_hom

instance [ConnectedSpace X] (Y : FiniteEtale X) :
    Finite (_root_.ConnectedComponents Y.left) := by
  let f : Y.left ⟶ X := Y.hom
  have : IsFinite f := Y.prop.toIsFinite
  have : Etale f := Y.prop.toEtale
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact f.isOpenMap.finite_connectedComponents_of_finite_preimage_singleton_of_connectedSpace
    f.isClosedMap (f.finite_preimage_singleton x)

open MorphismProperty

instance {Y : Scheme.{u}} [Nonempty Y] (g : Y ⟶ X) [ConnectedSpace X] :
    (pullback g).ReflectsIsomorphisms := by
  refine ⟨fun {A B} f hf ↦ ?_⟩
  let q := (pullback g).map f
  let : IsIso q := hf
  let : IsIso q.left :=
    (show IsIso ((forget Y ⋙ Over.forget Y).map q) from inferInstance)
  have hSquare := overPullback_map_isPullback g f.hom
  have hRank : f.left.finrank = 1 := by
    funext b
    change f.left.finrank b = 1
    by_contra hb
    let U : Set B.left := {x | f.left.finrank x = 1}ᶜ
    have hU : IsClopen U := (f.left.isLocallyConstant_finrank.isClopen_fiber 1).compl
    have himage : IsClopen ((B.hom : B.left → X) '' U) :=
      ⟨B.hom.isClosedMap U hU.isClosed, B.hom.isOpenMap U hU.isOpen⟩
    have hall : (B.hom : B.left → X) '' U = Set.univ :=
      IsClopen.eq_univ (α := X) himage ⟨B.hom b, b, hb, rfl⟩
    obtain ⟨y⟩ := ‹Nonempty Y›
    have hy : g y ∈ (B.hom : B.left → X) '' U := hall.symm ▸ Set.mem_univ (g y)
    obtain ⟨b', hb', hby⟩ := hy
    obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := B.hom) (g := g) b' y hby
    have hzrank : q.left.finrank z = f.left.finrank b' := by
      erw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hSquare z, hz]
    exact hb' (hzrank.symm.trans (congrFun (Scheme.Hom.finrank_eq_one_of_isIso q.left) z))
  let : IsIso f.left := (Scheme.Hom.isIso_iff_finrank_eq f.left).mpr hRank
  exact isIso_of_isIso_left f

end AlgebraicGeometry.FiniteEtale
