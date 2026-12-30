/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.NoetherianSpace
public import Nyll.AbelianVarieties.Geometry.GroupLaw
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
public import Nyll.SchemeTheory.Sheaves.IdealSheafDataReducedSubschemeVanishingIdealLeKer

import Mathlib.Order.OrderIsoNat

/-! # Closed submonoids over an algebraically closed field -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
open TopologicalSpace Scheme.IdealSheafData GoodReductionJacobian
open AbelianVarieties.NOSProofs.TranslationAutomorphisms.Translations (rtIso comp_rt const)

namespace GoodReductionJacobian.RelativeGroupLaw

section Restrict

variable {R : Type u} [CommRing R] {G H : Scheme.{u}} {f : G ⟶ Spec (.of R)}
  (i : H ⟶ G)

/-- Regard a test point of a subscheme as an ambient test point. -/
abbrev ambientPoint {T : Scheme.{u}} {t : T ⟶ Spec (.of R)}
    (x : SchemeHomOver t (i ≫ f)) : SchemeHomOver t f :=
  NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)

theorem ambientPoint_injective [Mono i] {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :
    Function.Injective (ambientPoint (f := f) (t := t) i) := by
  intro x y h
  exact Subtype.ext ((cancel_mono i).mp (congrArg Subtype.val h))

theorem ambientPoint_natural {T S : Scheme.{u}} {t : T ⟶ Spec (.of R)}
    {s : S ⟶ Spec (.of R)} (u : S ⟶ T) (hu : u ≫ t = s) (x : SchemeHomOver t (i ≫ f)) :
    ambientPoint i (schemeHomOverComp u hu x) = schemeHomOverComp u hu (ambientPoint i x) :=
  Subtype.ext (Category.assoc u x.val i)

/-- Restrict a group law through a monomorphism. Naturality of the lifted
operations follows from uniqueness, so the hypotheses need no coherence data. -/
theorem existsLawOnMono [Mono i] (L : RelativeGroupLaw R f)
    (product : ∀ (T : Scheme.{u}) (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t (i ≫ f)),
      ∃ z : SchemeHomOver t (i ≫ f),
        ambientPoint i z = L.mul t (ambientPoint i x) (ambientPoint i y))
    (identity : ∀ (T : Scheme.{u}) (t : T ⟶ Spec (.of R)),
      ∃ z : SchemeHomOver t (i ≫ f), ambientPoint i z = L.one t)
    (inverse : ∀ (T : Scheme.{u}) (t : T ⟶ Spec (.of R)) (x : SchemeHomOver t (i ≫ f)),
      ∃ z : SchemeHomOver t (i ≫ f), ambientPoint i z = L.inv t (ambientPoint i x)) :
    ∃ M : RelativeGroupLaw R (i ≫ f), ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) x y,
      ambientPoint i (M.mul t x y) = L.mul t (ambientPoint i x) (ambientPoint i y) := by
  choose m hm using product
  choose e he using identity
  choose v hv using inverse
  refine ⟨{ mul := fun t => m _ t
            one := fun t => e _ t
            inv := fun t => v _ t
            mul_assoc := ?_
            one_mul := ?_
            mul_one := ?_
            inv_mul_cancel := ?_
            mul_natural := ?_ }, fun t => hm _ t⟩
  · intro T t x y z
    apply ambientPoint_injective i t
    simp only [hm, L.mul_assoc]
  · intro T t x
    apply ambientPoint_injective i t
    rw [hm, he, L.one_mul]
  · intro T t x
    apply ambientPoint_injective i t
    rw [hm, he, L.mul_one]
  · intro T t x
    apply ambientPoint_injective i t
    rw [hm, hv, he, L.inv_mul_cancel]
  · intro T S t s u hu x y
    apply ambientPoint_injective i s
    rw [ambientPoint_natural, hm, L.mul_natural, hm, ambientPoint_natural, ambientPoint_natural]

end Restrict

end GoodReductionJacobian.RelativeGroupLaw

namespace AbelianVarieties.NOSProofs.ClosedSubgroups.GoodReductionJacobian.RelativeGroupLaw
namespace ClosedSubmonoid

variable {k : Type u} [Field k] {G : Scheme.{u}}

/-- The reduced closed subscheme supported on the given closed set. -/
abbrev redSub (Z : Closeds G) := (vanishingIdeal Z).subscheme

/-- The canonical closed immersion of the reduced subscheme. -/
abbrev redι (Z : Closeds G) : redSub Z ⟶ G := (vanishingIdeal Z).subschemeι

theorem factors (Z : Closeds G) {T : Scheme.{u}} [IsReduced T] (φ : T ⟶ G)
    (hφ : Set.range φ ⊆ Z) : ∃ a : T ⟶ redSub Z, a ≫ redι Z = φ :=
  ((vanishingIdeal Z).exists_lift_subschemeι_iff_range_subset_support φ).mpr
    (by simpa only [coe_support_vanishingIdeal] using hφ)

/-- Factor a map from a reduced scheme through its closed image. -/
def redLift (Z : Closeds G) {T : Scheme.{u}} [IsReduced T] (φ : T ⟶ G)
    (hφ : Set.range φ ⊆ Z) := (factors Z φ hφ).choose

@[reassoc (attr := simp)]
theorem redLift_ι (Z : Closeds G) {T : Scheme.{u}} [IsReduced T] (φ : T ⟶ G)
    (hφ : Set.range φ ⊆ Z) : redLift Z φ hφ ≫ redι Z = φ :=
  (factors Z φ hφ).choose_spec

variable [IsAlgClosed k]

theorem exists_clpt_eq {X : Scheme.{u}} (tX : X ⟶ Spec (.of k))
    [LocallyOfFiniteType tX] {s : X} (hs : IsClosed ({s} : Set X)) :
    ∃ x : SchemeHomOver (𝟙 (Spec (.of k))) tX, x.val (IsLocalRing.closedPoint k) = s := by
  obtain ⟨x, hx⟩ := (pointEquivClosedPoint tX).surjective ⟨s, hs⟩
  exact ⟨x, congrArg Subtype.val hx⟩

theorem isClosed_clpt {X : Scheme.{u}} (tX : X ⟶ Spec (.of k))
    [LocallyOfFiniteType tX] (x : SchemeHomOver (𝟙 (Spec (.of k))) tX) :
    IsClosed ({x.val (IsLocalRing.closedPoint k)} : Set X) :=
  (pointEquivClosedPoint tX x).property

/-- Extend a closed condition on rational points to a locally closed source. -/
theorem onPoints {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (D : Set X) (closed : IsClosed D) (C : Set X) (target : IsClosed C)
    (test : ∀ x : SchemeHomOver (𝟙 _) p, x.val (IsLocalRing.closedPoint k) ∈ D →
      x.val (IsLocalRing.closedPoint k) ∈ C) : D ⊆ C := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  have dense := JacobsonSpace.closure_inter_closedPoints_eq_closure closed.isLocallyClosed
  refine (subset_closure (s := D)).trans ?_
  rw [← dense]
  refine closure_minimal ?_ target
  rintro z ⟨hz, hclosed⟩
  obtain ⟨x, rfl⟩ := exists_clpt_eq p hclosed
  exact test x hz

/-- On a Noetherian space an injective closed self-map cannot carry
a closed set strictly into itself. -/
theorem stableImage [NoetherianSpace G] (u : G → G) (inj : Function.Injective u)
    (cl : IsClosedMap u) (Z : Closeds G) (stable : u '' (Z : Set G) ⊆ Z) :
    u '' (Z : Set G) = Z := by
  revert stable
  induction Z using WellFounded.induction (wellFounded_lt (α := Closeds G)) with
  | h C ih =>
  intro stable
  let D : Closeds G := ⟨u '' (C : Set G), cl _ C.isClosed⟩
  rcases (show D ≤ C from stable).eq_or_lt with h | h
  · exact congrArg (fun W : Closeds G => (W : Set G)) h
  · exact inj.image_injective (ih D h (Set.image_mono stable))

end ClosedSubmonoid
end AbelianVarieties.NOSProofs.ClosedSubgroups.GoodReductionJacobian.RelativeGroupLaw

open AbelianVarieties.NOSProofs.ClosedSubgroups.GoodReductionJacobian.RelativeGroupLaw
open ClosedSubmonoid

namespace GoodReductionJacobian.RelativeGroupLaw

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Scheme.{u}}
  {f : G ⟶ Spec (.of k)} [LocallyOfFiniteType f]

private theorem closedUnderInverse [QuasiCompact f] (L : RelativeGroupLaw k f)
    (Z : Closeds G) (one : (L.one (𝟙 _)).val (IsLocalRing.closedPoint k) ∈ Z)
    (prod : ∀ x y : SchemeHomOver (𝟙 _) f, x.val (IsLocalRing.closedPoint k) ∈ Z →
      y.val (IsLocalRing.closedPoint k) ∈ Z →
      (L.mul (𝟙 _) x y).val (IsLocalRing.closedPoint k) ∈ Z)
    (a : SchemeHomOver (𝟙 _) f) (ha : a.val (IsLocalRing.closedPoint k) ∈ Z) :
    (L.inv (𝟙 _) a).val (IsLocalRing.closedPoint k) ∈ Z := by
  have : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian G := {}
  have : NoetherianSpace G := IsNoetherian.noetherianSpace
  let move := (rtIso L a).schemeIsoToHomeo
  have action (x : SchemeHomOver (𝟙 _) f) :
      x.val ≫ L.translate a = (L.mul (𝟙 _) x a).val := by
    have fixed : const a (𝟙 _) = a := Subtype.ext (Category.id_comp a.val)
    exact (comp_rt L a _ x).trans (congrArg (fun y => (L.mul _ x y).val) fixed)
  have stable : (Z : Set G) ⊆ move ⁻¹' (Z : Set G) := by
    apply onPoints f _ Z.isClosed _ (Z.isClosed.preimage move.continuous)
    intro x hx
    change (x.val ≫ L.translate a) (IsLocalRing.closedPoint k) ∈ Z
    rw [action]
    exact prod x a hx ha
  have full := stableImage move move.injective move.isClosedMap Z
    (Set.image_subset_iff.mpr stable)
  have mem : move ((L.inv (𝟙 _) a).val (IsLocalRing.closedPoint k)) ∈ move '' (Z : Set G) := by
    rw [full]
    change ((L.inv (𝟙 _) a).val ≫ L.translate a) (IsLocalRing.closedPoint k) ∈ Z
    rw [action, L.inv_mul_cancel]
    exact one
  obtain ⟨z, hz, eq⟩ := mem
  exact move.injective eq ▸ hz

omit [LocallyOfFiniteType f] in
/-- A reduced test object can be checked on its rational points. -/
private theorem restrictReduced (Z : Closeds G) {X : Scheme.{u}} [IsReduced X]
    (t : X ⟶ Spec (.of k)) [LocallyOfFiniteType t] (x : SchemeHomOver t f)
    (lands : ∀ y : SchemeHomOver (𝟙 _) t,
      (y.val ≫ x.val) (IsLocalRing.closedPoint k) ∈ Z) :
    ∃ z : SchemeHomOver t (redι Z ≫ f), ambientPoint (redι Z) z = x := by
  have bound := onPoints t Set.univ isClosed_univ _ (Z.isClosed.preimage x.val.continuous)
    (fun y _ => lands y)
  have image : Set.range x.val ⊆ (Z : Set G) := by
    rintro _ ⟨y, rfl⟩
    exact bound (Set.mem_univ y)
  exact ⟨⟨redLift Z x.val image, by rw [redLift_ι_assoc, x.property]⟩,
    Subtype.ext (redLift_ι Z x.val image)⟩

theorem exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (Z : Set ↥G) (hZ : IsClosed Z)
    (hone : (L.one (𝟙 (Spec (CommRingCat.of k)))).val (IsLocalRing.closedPoint k) ∈ Z)
    (hmul : ∀ x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      x.val (IsLocalRing.closedPoint k) ∈ Z → y.val (IsLocalRing.closedPoint k) ∈ Z →
        (L.mul (𝟙 (Spec (CommRingCat.of k))) x y).val (IsLocalRing.closedPoint k) ∈ Z) :
    ∃ (H : Scheme.{u}) (i : H ⟶ G) (LH : RelativeGroupLaw k (i ≫ f)),
      IsClosedImmersion i ∧ IsReduced H ∧ Set.range i = Z ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) := by
  let C : Closeds G := ⟨Z, hZ⟩
  let i := redι C
  let p := i ≫ f
  let a : SchemeHomOver p f := ⟨i, rfl⟩
  have inside {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (x : SchemeHomOver t p) (z : T) :
      (ambientPoint i x).val z ∈ Z := by
    change i (x.val z) ∈ (C : Set G)
    rw [← range_subschemeι_vanishingIdeal C]
    exact ⟨_, rfl⟩
  have one : ∃ z : SchemeHomOver (𝟙 _) p, ambientPoint i z = L.one (𝟙 _) := by
    apply restrictReduced C
    intro y
    change (L.one (𝟙 _)).val (y.val (IsLocalRing.closedPoint k)) ∈ Z
    rw [show y.val (IsLocalRing.closedPoint k) =
      IsLocalRing.closedPoint k from Subsingleton.elim _ _]
    exact hone
  have inverse : ∃ z : SchemeHomOver p p, ambientPoint i z = L.inv p a := by
    apply restrictReduced C
    intro y
    have eq := congrArg Subtype.val (L.inv_natural p (𝟙 _) y.val y.property a)
    rw [schemeHomOverComp_coe] at eq
    rw [eq]
    exact closedUnderInverse L C hone hmul _ (inside y (IsLocalRing.closedPoint k))
  let q := pullback.fst p p ≫ p
  let left : SchemeHomOver q p := ⟨pullback.fst p p, rfl⟩
  let right : SchemeHomOver q p := ⟨pullback.snd p p, pullback.condition.symm⟩
  have : IsLocallyNoetherian (redSub C) := LocallyOfFiniteType.isLocallyNoetherian p
  have : PerfectField k := IsAlgClosed.perfectField k
  have : GeometricallyReduced p := AlgebraicGeometry.geometricallyReduced_of_isReduced p
  have product : ∃ z : SchemeHomOver q p,
      ambientPoint i z = L.mul q (ambientPoint i left) (ambientPoint i right) := by
    apply restrictReduced C
    intro y
    have eq := congrArg Subtype.val (L.mul_natural q (𝟙 _) y.val y.property
      (ambientPoint i left) (ambientPoint i right))
    rw [schemeHomOverComp_coe] at eq
    rw [eq, ← ambientPoint_natural, ← ambientPoint_natural]
    exact hmul _ _
      (inside (schemeHomOverComp y.val y.property left) (IsLocalRing.closedPoint k))
      (inside (schemeHomOverComp y.val y.property right) (IsLocalRing.closedPoint k))
  obtain ⟨o, ho⟩ := one
  obtain ⟨v, hv⟩ := inverse
  obtain ⟨m, hm⟩ := product
  suffices ∃ M : RelativeGroupLaw k p, ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) x y,
      ambientPoint i (M.mul t x y) = L.mul t (ambientPoint i x) (ambientPoint i y) by
    obtain ⟨M, compat⟩ := this
    exact ⟨redSub C, i, M, inferInstance, inferInstance, range_subschemeι_vanishingIdeal C, compat⟩
  apply existsLawOnMono i L
  · intro T t x y
    let w := pullback.lift x.val y.val (x.property.trans y.property.symm)
    have over : w ≫ q = t := by unfold q; rw [← Category.assoc, pullback.lift_fst, x.property]
    have fst : schemeHomOverComp w over left = x := Subtype.ext (pullback.lift_fst _ _ _)
    have snd : schemeHomOverComp w over right = y := Subtype.ext (pullback.lift_snd _ _ _)
    refine ⟨schemeHomOverComp w over m, ?_⟩
    rw [ambientPoint_natural, hm, L.mul_natural, ← ambientPoint_natural, ← ambientPoint_natural,
      fst, snd]
  · intro T t
    refine ⟨schemeHomOverComp t (Category.comp_id t) o, ?_⟩
    rw [ambientPoint_natural, ho, L.one_natural]
  · intro T t x
    refine ⟨schemeHomOverComp x.val x.property v, ?_⟩
    rw [ambientPoint_natural, hv, L.inv_natural] ; rfl

end GoodReductionJacobian.RelativeGroupLaw
