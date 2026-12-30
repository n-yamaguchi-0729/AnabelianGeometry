/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.JacobsonSpace
public import Nyll.SchemeTheory.LocalGeometry.RationalSectionFieldPoints

import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ResidueField
import Nyll.SchemeTheory.Etale.FiniteGeometricPoints
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.AlgClosedField
import StacksFrontier.Topology.Jacobson.ConstructibleClosedPoints
import Mathlib.RingTheory.Spectrum.Prime.Jacobson

/-!
# Closed points, constructible images and geometric surjectivity
-/

@[expose] public section

section

namespace AlgebraicGeometry
universe u

open CategoryTheory CategoryTheory.Limits

/-- A surjective morphism locally of finite type lifts points over an algebraically closed field. -/
theorem exists_comp_eq_of_surjective_of_locallyOfFiniteType_of_isAlgClosed
    {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
        [Surjective f]
    (y : Spec (.of K) ⟶ Y) :
    ∃ x : Spec (.of K) ⟶ X, x ≫ f = y := by
  let p := pullback.snd f y
  obtain ⟨s, hs, -⟩ := exists_comp_eq_of_surjective_of_isAlgClosed
    p (𝟙 _) p (Category.comp_id p) (𝟙 _) (Category.id_comp _)
  let x := (f.geometricLiftEquivFiberSection y).symm ⟨s, hs⟩
  exact ⟨x.val, x.property⟩

end AlgebraicGeometry
end

section

open CategoryTheory Topology

namespace AlgebraicGeometry

universe u

/-- Closed points detect surjectivity of a quasi-compact, locally finitely presented morphism
with Jacobson target. -/
theorem surjective_of_closedPoints_subset_range_of_jacobson {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [QuasiCompact f] [JacobsonSpace Y]
    (h : closedPoints Y ⊆ Set.range f.base) : Surjective f := by
  refine ⟨fun y => ?_⟩
  by_contra hy
  have hconstructible : IsLocallyConstructible (Set.range f.base) := by
    simpa only [Set.image_univ] using
      f.isLocallyConstructible_image (s := Set.univ) IsLocallyConstructible.univ
  obtain ⟨U, hU, hUopen, hrange⟩ := hconstructible y
  have hUembedding := hUopen.isOpenEmbedding_subtypeVal
  have : JacobsonSpace U := .of_isOpenEmbedding hUembedding
  obtain ⟨z, hz, hzclosed⟩ :=
    JacobsonSpace.nonempty_inter_closedPoints_of_isConstructible hrange.compl
      ⟨⟨y, mem_of_mem_nhds hU⟩, hy⟩
  have hzY : z.val ∈ closedPoints Y := by
    rw [← hUembedding.preimage_closedPoints (X := U) (Y := Y)] at hzclosed
    exact hzclosed
  exact hz (h hzY)

end AlgebraicGeometry

end

section

universe u

open CategoryTheory Topology

theorem _root_.PrimeSpectrum.eq_univ_of_isOpen_of_nonempty_of_forall_isMaximal
    {A : Type u} [CommRing A] [IsJacobsonRing A]
    (U : Set (PrimeSpectrum A)) (hU : IsOpen U) (hne : U.Nonempty)
    (htrans : ∀ P Q : PrimeSpectrum A, P.asIdeal.IsMaximal → Q.asIdeal.IsMaximal → P ∈ U → Q ∈ U) :
    U = Set.univ := by
  obtain ⟨P, hP, hPc⟩ := nonempty_inter_closedPoints hne hU.isLocallyClosed
  apply Set.eq_univ_of_forall
  intro q
  by_contra hq
  obtain ⟨Q, hQ, hQc⟩ :=
    nonempty_inter_closedPoints (Z := Uᶜ) ⟨q, hq⟩ hU.isClosed_compl.isLocallyClosed
  exact hQ (htrans P Q ((PrimeSpectrum.isClosed_singleton_iff_isMaximal P).mp hPc)
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal Q).mp hQc) hP)

/-- Near a point, a constructible predicate agrees with its value there on specializations. -/
private lemma specializationAgreement {X : Type u} [TopologicalSpace X] (x : X)
    {s : Set X} (hs : IsConstructible s) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, x ⤳ y → (y ∈ s ↔ x ∈ s) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    by_cases hx : x ∈ U
    · exact ⟨U, hU, hx, fun _ hy _ => iff_of_true hy hx⟩
    · exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ h =>
        iff_of_false (fun hy => hx (h.mem_open hU hy)) hx⟩
  | union _ _ _ _ left right =>
    obtain ⟨U, ho, hx, hu⟩ := left
    obtain ⟨V, hp, hz, hv⟩ := right
    exact ⟨U ∩ V, ho.inter hp, ⟨hx, hz⟩, fun y hy h =>
      or_congr (hu y hy.1 h) (hv y hy.2 h)⟩
  | compl _ _ ih =>
    obtain ⟨U, ho, hx, hu⟩ := ih
    exact ⟨U, ho, hx, fun y hy h => not_congr (hu y hy h)⟩

theorem _root_.Topology.IsConstructible.mem_of_mem_closure_of_forall_specializes
    {X : Type u} [TopologicalSpace X] {s : Set X} (hs : Topology.IsConstructible s)
    {x : X} (hx : x ∈ closure s) (hgen : ∀ y ∈ s, x ⤳ y) : x ∈ s := by
  obtain ⟨U, ho, hu, agree⟩ := specializationAgreement x hs
  obtain ⟨y, hy, hys⟩ := mem_closure_iff.mp hx U ho hu
  exact (agree y hy (hgen y hys)).mp hys

namespace AlgebraicGeometry

theorem mem_image_of_mem_closure_image_of_forall_specializes
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] [QuasiCompact f]
    [CompactSpace Y] [QuasiSeparatedSpace Y] {C : Set X} (hC : Topology.IsConstructible C)
    {y : Y} (hy : y ∈ closure (f.base '' C)) (hgen : ∀ c ∈ C, y ⤳ f.base c) :
    y ∈ f.base '' C := by
  obtain ⟨U, ho, hu, agree⟩ := specializationAgreement y (f.isConstructible_image hC)
  obtain ⟨_, hw, c, hc, rfl⟩ := mem_closure_iff.mp hy U ho hu
  exact (agree _ hw (hgen c hc)).mp (Set.mem_image_of_mem f.base hc)

theorem surjective_of_forall_exists_comp_eq_of_isAlgClosed
    {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType g]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (h : ∀ y : Spec (CommRingCat.of K) ⟶ Y, y ≫ g = 𝟙 _ →
      ∃ x : Spec (CommRingCat.of K) ⟶ X, x ≫ f = y) :
    Surjective f := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace g
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  apply surjective_of_closedPoints_subset_range_of_jacobson
  intro y hy
  obtain ⟨p, hp⟩ := (pointEquivClosedPoint g).surjective ⟨y, hy⟩
  obtain ⟨a, ha⟩ := h p.val p.property
  refine ⟨a (IsLocalRing.closedPoint K), ?_⟩
  change (a ≫ f) (IsLocalRing.closedPoint K) = y
  rw [ha]
  exact congrArg Subtype.val hp

end AlgebraicGeometry

end

section

namespace AlgebraicGeometry.Scheme
universe u

open CategoryTheory

/-- A closed point of a locally finite type scheme over a field lifts over an algebraically closed
extension of the field. -/
theorem exists_SpecMap_comp_eq_of_isAlgClosed_of_isClosed_singleton
    {k₀ : Type u} [Field k₀] {F : Scheme.{u}} (f : F ⟶ Spec (CommRingCat.of k₀))
        [LocallyOfFiniteType f]
    (k : Type u) [Field k] [Algebra k₀ k] [IsAlgClosed k]
    (y : F) (hy : IsClosed ({y} : Set F)) :
    ∃ z : Spec (CommRingCat.of k) ⟶ F,
      z ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k₀ k)) ∧ z.base (IsLocalRing.closedPoint k) =
          y := by
  let q := F.fromSpecResidueField y
  have : IsClosedImmersion q := isClosed_singleton_iff_isClosedImmersion.mp hy
  have : Surjective (q ≫ f) := by
    exact ⟨fun z => ⟨IsLocalRing.closedPoint (F.residueField y), Subsingleton.elim _ z⟩⟩
  obtain ⟨a, ha⟩ := exists_comp_eq_of_surjective_of_locallyOfFiniteType_of_isAlgClosed
    (q ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k₀ k)))
  refine ⟨a ≫ q, (Category.assoc a q f).trans ha, ?_⟩
  change q (a (IsLocalRing.closedPoint k)) = y
  exact F.fromSpecResidueField_apply y _

end AlgebraicGeometry.Scheme
end
