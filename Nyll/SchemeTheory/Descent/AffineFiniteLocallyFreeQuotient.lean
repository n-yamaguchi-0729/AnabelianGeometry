/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import StacksFrontier.AlgebraicGeometry.GroupScheme.Relations.PreRelations
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.GroupoidOfEquivalenceRelation
public import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.AffineQuotient

/-! # The invariant quotient of an affine finite locally free relation

View the given pair over the terminal scheme. Its monicity and
pointwise equivalence produce a Stacks groupoid, whose invariant
spectrum has exactly the prescribed kernel pair (Tag 03BM).
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Scheme_exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace Q1AFF

open Stacks.Groupoids Stacks.Morphisms

/-- Affine test points as homomorphisms out of the global sections. -/
noncomputable def points (X : Scheme.{u}) [IsAffine X] (T : Type u) [CommRing T] :
    (Γ(X, ⊤) →+* T) ≃ (Spec (.of T) ⟶ X) :=
  Spec.homEquivRingHom.symm.trans (Iso.homCongr (Iso.refl _) X.isoSpec.symm)

theorem points_comp {X R : Scheme.{u}} [IsAffine X] [IsAffine R] (s : R ⟶ X)
    {T : Type u} [CommRing T] (r : Γ(R, ⊤) →+* T) :
    points R T r ≫ s = points X T (r.comp s.appTop.hom) := by
  simp only [points, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.symm_hom,
    Category.id_comp, Category.assoc]
  change Spec.map (CommRingCat.ofHom r) ≫ R.isoSpec.inv ≫ s =
    Spec.map (CommRingCat.ofHom (r.comp s.appTop.hom)) ≫ X.isoSpec.inv
  rw [← Scheme.isoSpec_inv_naturality, ← Spec.map_comp_assoc,
    CommRingCat.ofHom_comp, CommRingCat.ofHom_hom]

theorem range_sup_range_eq_top {X R : Scheme.{u}} [IsAffine X] [IsAffine R] (s t : R ⟶ X)
    [IsFinite s]
    (hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b) :
    s.appTop.hom.range ⊔ t.appTop.hom.range = ⊤ := by
  let D := s.appTop.hom.range ⊔ t.appTop.hom.range
  let d : CommRingCat.of D ⟶ Γ(R, ⊤) := CommRingCat.ofHom D.subtype
  have ep : Epi d := by
    constructor
    intro T f g e
    have restrict (a : R ⟶ X) (h : a.appTop.hom.range ≤ D) :
        points R T f.hom ≫ a = points R T g.hom ≫ a := by
      rw [points_comp, points_comp]
      apply congrArg (points X T)
      exact RingHom.ext fun x => congrArg
        (fun u : CommRingCat.of D ⟶ T => u.hom ⟨a.appTop.hom x, h ⟨x, rfl⟩⟩) e
    have he := (points R T).injective
      (hmono _ _ (restrict s le_sup_left) (restrict t le_sup_right))
    exact ConcreteCategory.hom_ext _ _ (DFunLike.congr_fun he)
  let u := s.appTop.hom.codRestrict D (fun x =>
    (le_sup_left : s.appTop.hom.range ≤ D) ⟨x, rfl⟩)
  have fin : RingHom.Finite (d.hom.comp u) := s.finite_appTop
  have onto := RingHom.surjective_of_epi_of_finite d (RingHom.Finite.of_comp_finite fin)
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := onto x
  exact y.property

theorem equivalence_ringPoints {X R : Scheme.{u}} [IsAffine X] [IsAffine R] (s t : R ⟶ X)
    (hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    (T : Type u) [CommRing T] :
    _root_.Equivalence fun x y : Γ(X, ⊤) →+* T =>
      ∃ φ : Γ(R, ⊤) →+* T, φ.comp s.appTop.hom = x ∧ φ.comp t.appTop.hom = y := by
  have E := hequiv (Spec (.of T))
  have matchPoint (x y : Γ(X, ⊤) →+* T) :
      (∃ r : Γ(R, ⊤) →+* T, r.comp s.appTop.hom = x ∧ r.comp t.appTop.hom = y) ↔
      ∃ a : Spec (.of T) ⟶ R, a ≫ s = points X T x ∧ a ≫ t = points X T y := by
    constructor
    · rintro ⟨r, rfl, rfl⟩
      exact ⟨points R T r, points_comp s r, points_comp t r⟩
    · rintro ⟨a, h, k⟩
      obtain ⟨r, rfl⟩ := (points R T).surjective a
      rw [points_comp] at h k
      exact ⟨r, (points X T).injective h, (points X T).injective k⟩
  exact ⟨fun x => (matchPoint x x).mpr (E.refl _),
    fun e => (matchPoint _ _).mpr (E.symm ((matchPoint _ _).mp e)),
    fun e h => (matchPoint _ _).mpr (E.trans ((matchPoint _ _).mp e) ((matchPoint _ _).mp h))⟩

/-- The affine quotient conclusion as a predicate on an ordered pair. -/
def HasAffineQuotient {X R : Scheme.{u}} (s t : R ⟶ X) : Prop :=
  ∃ (Y : Scheme.{u}) (_ : IsAffine Y) (p : X ⟶ Y) (w : s ≫ p = t ≫ p),
    IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
    IsPullback s t p p ∧ Nonempty (IsColimit (Cofork.ofπ p w))

theorem quotient_groupoid {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    [IsEquivalenceRelation G.target G.source] :
    HasAffineQuotient G.target.left G.source.left := by
  let p := GroupoidScheme.objectsToInvariantSpectrum G
  obtain ⟨fin, flat, fp⟩ :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation p).mp
      (GroupoidScheme.isFiniteLocallyFree_objectsToInvariantSpectrum G)
  have surj : Surjective p := ⟨GroupoidScheme.surjective_objectsToInvariantSpectrum G⟩
  have pair : IsKernelPair p G.target.left G.source.left :=
    GroupoidScheme.isPullback_objectsToInvariantSpectrum G
  exact ⟨Spec (CommRingCat.of (invariantRing G)), inferInstance, p, pair.w, fin, flat, fp, surj,
    pair,
    ⟨pair.toCoequalizer (regularEpiOfEffectiveEpi p)⟩⟩

theorem quotient_relation {S : Scheme.{u}} {U P : Over S} [IsAffine U.left] [IsAffine P.left]
    (j : Stacks.Groupoids.PreRelation P U) [IsFiniteLocallyFree j.source.left]
    [IsFiniteLocallyFree j.target.left] [IsEquivalenceRelation j.target j.source] :
    HasAffineQuotient j.target.left j.source.left := by
  obtain ⟨G, ⟨ob, ar, src, tgt⟩, _⟩ := existsUnique_groupoidScheme_of_isEquivalenceRelation j
  subst U
  subst P
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at src tgt
  have : IsFiniteLocallyFree G.target.left := by rw [tgt]; infer_instance
  have : IsFiniteLocallyFree G.source.left := by rw [src]; infer_instance
  have : IsEquivalenceRelation G.target G.source := by rw [tgt, src]; infer_instance
  rw [← tgt, ← src]
  exact quotient_groupoid G

theorem quotient_pair {S : Scheme.{u}} {U P : Over S} [IsAffine U.left] [IsAffine P.left]
    (a b : P ⟶ U) [IsFiniteLocallyFree a.left] [IsFiniteLocallyFree b.left]
    [IsEquivalenceRelation a b] : HasAffineQuotient a.left b.left := by
  let j : Stacks.Groupoids.PreRelation P U := prod.lift a b
  have left : j.target = a := prod.lift_fst _ _
  have right : j.source = b := prod.lift_snd _ _
  have : IsFiniteLocallyFree j.target.left := by rw [left]; infer_instance
  have : IsFiniteLocallyFree j.source.left := by rw [right]; infer_instance
  have : IsEquivalenceRelation j.target j.source := by rw [left, right]; infer_instance
  rw [← left, ← right]
  exact quotient_relation j

/-- Transfer a relation on scheme-valued points to the terminal slice. -/
theorem pointwise_relation {P U : Over (⊤_ Scheme.{u})} (j : Stacks.Groupoids.PreRelation P U)
    (hequiv : ∀ T : Scheme.{u}, _root_.Equivalence fun x y : T ⟶ U.left =>
      ∃ r : T ⟶ P.left, r ≫ j.target.left = x ∧ r ≫ j.source.left = y) :
    Stacks.Groupoids.IsPreEquivalenceRelation j := by
  intro D
  have E := hequiv D.left
  have lift (x y : D ⟶ U) (h : ∃ r : D.left ⟶ P.left,
    r ≫ j.target.left = x.left ∧ r ≫ j.source.left = y.left) :
      j.Rel x y := by
    obtain ⟨r, hs, ht⟩ := h
    refine ⟨Over.homMk r (terminal.hom_ext _ _), ?_, ?_⟩
    · exact Over.OverMorphism.ext hs
    · exact Over.OverMorphism.ext ht
  have forget {x y : D ⟶ U} (h : j.Rel x y) :
      ∃ r : D.left ⟶ P.left, r ≫ j.target.left = x.left ∧ r ≫ j.source.left = y.left := by
    obtain ⟨r, hr, ht⟩ := h
    exact ⟨r.left, congrArg (fun h : D ⟶ U => h.left) hr, congrArg (fun h : D ⟶ U => h.left) ht⟩
  exact ⟨fun x => lift x x (E.refl _), fun h => lift _ _ (E.symm (forget h)),
    fun h k => lift _ _ (E.trans (forget h) (forget k))⟩

theorem main {X R : Scheme.{u}} [IsAffine X] (s t : R ⟶ X)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b)
    (hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y) :
    ∃ (Y : Scheme.{u}) (_ : IsAffine Y) (p : X ⟶ Y) (w : s ≫ p = t ≫ p),
      IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      IsPullback s t p p ∧ Nonempty (IsColimit (Cofork.ofπ p w)) := by
  let P := Over.mk (terminal.from R)
  let U := Over.mk (terminal.from X)
  let a : P ⟶ U := Over.homMk s (terminal.hom_ext _ _)
  let b : P ⟶ U := Over.homMk t (terminal.hom_ext _ _)
  let j : Stacks.Groupoids.PreRelation P U := prod.lift a b
  have left : j.target = a := prod.lift_fst _ _
  have right : j.source = b := prod.lift_snd _ _
  have mono : Mono j := by
    constructor
    intro D x y h
    have ha : x ≫ a = y ≫ a := by
      rw [← left]
      exact (Category.assoc x j prod.fst).symm.trans
        ((congrArg (· ≫ prod.fst) h).trans (Category.assoc y j prod.fst))
    have hb : x ≫ b = y ≫ b := by
      rw [← right]
      exact (Category.assoc x j prod.snd).symm.trans
        ((congrArg (· ≫ prod.snd) h).trans (Category.assoc y j prod.snd))
    exact Over.OverMorphism.ext (hmono _ _ (congrArg (fun h : D ⟶ U => h.left) ha)
      (congrArg (fun h : D ⟶ U => h.left) hb))
  have rel : Stacks.Groupoids.IsPreEquivalenceRelation j := by
    apply pointwise_relation
    rw [left, right]
    exact hequiv
  have eq := (isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation j).mpr ⟨mono, rel⟩
  rw [left, right] at eq
  have : IsAffine P.left := isAffine_of_isAffineHom s
  have : IsAffine U.left := ‹IsAffine X›
  have : IsFiniteLocallyFree a.left :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation s).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  have : IsFiniteLocallyFree b.left :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation t).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  exact quotient_pair a b

end Q1AFF

theorem
    _root_.AlgebraicGeometry.Scheme.exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation
    {X R : Scheme.{u}} [IsAffine X] (s t : R ⟶ X)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b)
    (hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y) :
    ∃ (Y : Scheme.{u}) (_ : IsAffine Y) (p : X ⟶ Y) (w : s ≫ p = t ≫ p),
      IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      IsPullback s t p p ∧ Nonempty (IsColimit (Cofork.ofπ p w)) :=
  Q1AFF.main s t hmono hequiv
end Scheme_exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation
end AlgebraicCurves.Geometry.Schemes.Proofs
end ProofImplementation
