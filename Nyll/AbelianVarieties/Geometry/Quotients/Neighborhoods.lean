/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.Topology.Sober.Generization

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.Sober
public import Mathlib.Tactic.Choose
public import Nyll.AbelianVarieties.Geometry.GroupLaw
public import Nyll.AbelianVarieties.Geometry.Quotients.FiniteSlices
public import Nyll.AbelianVarieties.Geometry.PartialActions.Maximality
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
public import Nyll.SchemeTheory.Affine.OpenNeighborhoods
public import Nyll.SchemeTheory.LocalGeometry.DVRLifts
public import Nyll.AbelianVarieties.Basic
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Action
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Affine neighborhoods for relative group quotients

Translation and specialization produce common neighborhoods, spread étaleness along
an action, and descend affine neighborhoods through finite flat covers.
-/

@[expose] public section

section
namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra TopologicalSpace
open AbelianVarieties.NOSProofs.TranslationSpecialization.Specialization (rightMul comp_rightMul)

universe u

section

variable {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (.of R)}
  (L : RelativeGroupLaw R g) (U : B.Opens)

/-- The translations that miss the chart at a residue-field point. -/
private noncomputable def excluded (x : B) : Set B :=
  let a := B.fromSpecResidueField x
  (pullback.fst g (a ≫ g)) '' ((rightMul L (a ≫ g) ⟨a, rfl⟩) ⁻¹' (U : Set B)ᶜ)

private theorem excludedOfMiss {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
    (a : SchemeHomOver t g) (y : ↥(pullback t g))
    (bad : (L.mul (pullback.fst t g ≫ t)
      ⟨pullback.fst t g ≫ a.val, by rw [Category.assoc, a.property]⟩
      ⟨pullback.snd t g, pullback.condition.symm⟩).val y ∉ U) :
    a.val (pullback.fst t g y) ∈ excluded L U (pullback.snd t g y) := by
  let p := pullback.fst t g
  let q := pullback.snd t g
  let b := B.fromSpecResidueField (q y)
  let r := (pullback t g).fromSpecResidueField y
  let u := Spec.map (q.residueFieldMap y)
  have nat : u ≫ b = r ≫ q := q.SpecMap_residueFieldMap_fromSpecResidueField y
  have base : u ≫ b ≫ g = r ≫ p ≫ t := by
    rw [← Category.assoc, nat, Category.assoc, pullback.condition]
  have over : (r ≫ p ≫ a.val) ≫ g = u ≫ b ≫ g := by
    rw [Category.assoc, Category.assoc, a.property, base]
  let v := pullback.lift (f := g) (g := b ≫ g) (r ≫ p ≫ a.val) u over
  let o : Spec (CommRingCat.of ((pullback t g).residueField y)) := IsLocalRing.closedPoint _
  have ro : r o = y := Scheme.fromSpecResidueField_apply _ _
  refine ⟨v o, ?_, ?_⟩
  · intro mem
    change (v ≫ rightMul L (b ≫ g) ⟨b, rfl⟩) o ∈ U at mem
    have eq := comp_rightMul L (b ≫ g) ⟨b, rfl⟩ v (r ≫ p ≫ t)
      ((pullback.lift_snd_assoc _ _ _ _).trans base)
    have h := congrArg Subtype.val (L.mul_natural (p ≫ t) _ r rfl
      ⟨p ≫ a.val, by rw [Category.assoc, a.property]⟩ ⟨q, pullback.condition.symm⟩)
    have mult := eq.trans ((L.mul_val_congr (pullback.lift_fst _ _ _)
      ((pullback.lift_snd_assoc _ _ _ _).trans nat)).trans h.symm)
    rw [mult] at mem
    apply bad
    rw [← ro]
    exact mem
  · change (v ≫ pullback.fst g (b ≫ g)) o = _
    rw [pullback.lift_fst]
    exact congrArg (fun x => a.val (p x)) ro

private theorem closedSpecialization (g : B ⟶ Spec (.of R)) [Smooth g] (x : B) :
    ∃ b : B, x ⤳ b ∧ ∀ y : B, b ⤳ y → g y = g b → y = b := by
  let p := g.fiberι (g x)
  have : LocallyOfFiniteType (g.fiberToSpecResidueField (g x)) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
      (IsPullback.of_hasPullback g ((Spec (.of R)).fromSpecResidueField (g x))) inferInstance
  have : JacobsonSpace (g.fiber (g x)) :=
    LocallyOfFiniteType.jacobsonSpace (g.fiberToSpecResidueField (g x))
  obtain ⟨z, hz, cl⟩ := nonempty_inter_closedPoints
    (Z := closure {g.asFiber x}) ⟨_, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  refine ⟨p z, ?_, ?_⟩
  · have sp := (specializes_iff_mem_closure.mpr hz).map p.continuous
    rwa [show p (g.asFiber x) = x from g.fiberι_asFiber x] at sp
  · intro y h hy
    have mem : y ∈ Set.range (g.fiberι (g x)) := by
      rw [Scheme.Hom.range_fiberι]
      exact hy.trans (g.fiberHomeo (g x) z).property
    obtain ⟨w, rfl⟩ := mem
    have hw : w ∈ ({z} : Set _) := (p.isEmbedding.isInducing.specializes_iff.mp h).mem_closed cl rfl
    exact congrArg p (Set.mem_singleton_iff.mp hw)

include L in
private theorem maximalInFiber (a : Spec (.of R)) :
    ∃ b : B, g b = a ∧ ∀ y : B, y ⤳ b → g y = a → y = b := by
  let x := (L.one (𝟙 _)).val a
  have hx : x ∈ Set.range (g.fiberι a) := by
    rw [Scheme.Hom.range_fiberι]
    change ((L.one (𝟙 _)).val ≫ g) a = a
    rw [(L.one _).property]
    rfl
  obtain ⟨w, _⟩ := hx
  let C : irreducibleComponents (g.fiber a) :=
    ⟨irreducibleComponent w, irreducibleComponent_mem_irreducibleComponents _⟩
  let η := genericPoints.ofComponent C
  refine ⟨g.fiberι a η.val, (g.fiberHomeo a η.val).property, ?_⟩
  intro y sp hy
  obtain ⟨z, rfl⟩ : y ∈ Set.range (g.fiberι a) := by rw [Scheme.Hom.range_fiberι]; exact hy
  exact congrArg (g.fiberι a)
    (TopologicalSpace.forall_specializes_eq_of_mem_genericPoints η.property z
    ((g.fiberι a).isEmbedding.isInducing.specializes_iff.mp sp))

end

theorem exists_opens_forall_mul_base_mem_of_forall_specializes_mem
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} [Smooth g] [IsSeparated g] [QuasiCompact g]
    (LB : RelativeGroupLaw R g) (U : B.Opens)
    (hU : ∀ b : B, (∀ y : B, y ⤳ b → g.base y = g.base b → y = b) → b ∈ U)
    (S : Finset B) :
    ∃ Z : B.Opens, (∃ z : B, z ∈ Z ∧ g.base z = IsLocalRing.closedPoint R) ∧
      ∀ z : B, z ∈ Z → g.base z = IsLocalRing.closedPoint R →
      ∀ (R' : Type u) [CommRing R'] [IsLocalRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')]
        [Module.Finite R R']
        (γ : Spec (CommRingCat.of R') ⟶ B) (hγ : γ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R
          R'))),
        γ.base (IsLocalRing.closedPoint R') = z →
      ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ B)
        (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R'))
        (hx : x ≫ g = t ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))),
        x.base (IsLocalRing.closedPoint K) ∈ S →
        (LB.mul (t ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
            (schemeHomOverComp t rfl (⟨γ, hγ⟩ : SchemeHomOver (Spec.map (CommRingCat.ofHom
              (algebraMap R R'))) g))
            ⟨x, hx⟩).val.base (IsLocalRing.closedPoint K) ∈ U := by
  classical
  choose b specializes closed using closedSpecialization g
  let bad := ⋃ x ∈ (S : Set B), closure (excluded LB U (b x))
  have hbad : IsClosed bad := S.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
  obtain ⟨η, base, maximal⟩ := maximalInFiber LB (IsLocalRing.closedPoint R)
  refine ⟨⟨badᶜ, hbad.isOpen_compl⟩, ⟨η, ?_, base⟩, ?_⟩
  · intro hit
    obtain ⟨x, _, hx⟩ := Set.mem_iUnion₂.mp hit
    exact LB.avoidsBadTranslations
      U hU (b x) (closed x) η base maximal hx
  intro z hz _ A _ _ _ _ _ γ hγ eq K _ x t hx mem
  let π := Spec.map (CommRingCat.ofHom (algebraMap R A))
  have : IsFinite π := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  let a : SchemeHomOver π g := ⟨γ, hγ⟩
  let p := pullback.fst π g
  let q := pullback.snd π g
  let m := (LB.mul (p ≫ π) ⟨p ≫ γ, by rw [Category.assoc, hγ]⟩
    ⟨q, pullback.condition.symm⟩).val
  have closedImage : IsClosed (q '' (m ⁻¹' (U : Set B)ᶜ)) :=
    q.isClosedMap _ (U.isOpen.isClosed_compl.preimage m.continuous)
  let o : Spec (.of K) := IsLocalRing.closedPoint K
  have avoid : x o ∉ q '' (m ⁻¹' (U : Set B)ᶜ) := by
    intro outside
    obtain ⟨y, hy, qy⟩ := (specializes (x o)).mem_closed closedImage outside
    have miss := excludedOfMiss LB U π a y hy
    rw [show pullback.snd π g y = b (x o) from qy] at miss
    have sp : γ (p y) ⤳ z := by
      rw [← eq]
      exact (IsLocalRing.specializes_closedPoint _).map γ.continuous
    apply hz
    exact Set.mem_iUnion₂.mpr ⟨x o, mem, sp.mem_closed isClosed_closure (subset_closure miss)⟩
  let v : Spec (.of K) ⟶ pullback π g := pullback.lift t x hx.symm
  have nat := congrArg Subtype.val (LB.mul_natural (p ≫ π) (t ≫ π) v
    (pullback.lift_fst_assoc _ _ _ _) ⟨p ≫ γ, by rw [Category.assoc, hγ]⟩
    ⟨q, pullback.condition.symm⟩)
  have e : v ≫ m = (LB.mul (t ≫ π) (schemeHomOverComp t rfl a) ⟨x, hx⟩).val :=
    nat.trans (LB.mul_val_congr (pullback.lift_fst_assoc _ _ _ _) (pullback.lift_snd _ _ _))
  by_contra miss
  apply avoid
  refine ⟨v o, ?_, ?_⟩
  · change (v ≫ m) o ∉ U
    rwa [e]
  · change (v ≫ pullback.snd π g) o = x o
    rw [pullback.lift_snd]

end GoodReductionJacobian.RelativeGroupLaw
end

section
namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.FiniteSliceLocus.FiniteLocus

universe u

private theorem translateEtale {X Y : Scheme.{u}} (m : X ⟶ Y) (W : X.Opens)
    (hw : Etale (W.ι ≫ m)) (s : X ≅ X) (t : Y ≅ Y) (h : s.hom ≫ m = m ≫ t.hom) :
    Etale ((s.hom ⁻¹ᵁ W).ι ≫ m) := by
  have eq : (s.hom ∣_ W) ≫ (W.ι ≫ m) ≫ t.inv = (s.hom ⁻¹ᵁ W).ι ≫ m := by
    rw [Category.assoc W.ι, ← Category.assoc, morphismRestrict_ι,
      Category.assoc, ← Category.assoc s.hom, h, Category.assoc, t.hom_inv_id, Category.comp_id]
  rw [← eq]
  infer_instance

theorem exists_opens_etale_preimage_snd_action_of_etale_nhds
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S' : Scheme.{u}) (j' : S' ⟶ G) [LocallyOfFiniteType (j' ≫ f)]
    (eS : Spec (CommRingCat.of k) ⟶ S') (heS : eS ≫ j' ≫ f = 𝟙 _)
    (W : (pullback (i ≫ f) (j' ≫ f)).Opens)
    (hzW : pullback.lift (LN.one (𝟙 _)).val eS ((LN.one (𝟙 _)).property.trans heS.symm)
      (IsLocalRing.closedPoint k) ∈ W)
    (hW : Etale (W.ι ≫ (pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙 N) j' (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action
            i))) :
    ∃ S₀ : S'.Opens, eS (IsLocalRing.closedPoint k) ∈ S₀ ∧
      Etale ((pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀).ι ≫ (pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙
        N) j' (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i))
            := by
  classical
  let p := pullback.fst (i ≫ f) (j' ≫ f)
  let q := pullback.snd (i ≫ f) (j' ≫ f)
  let s := pairNS i j' (LN.one (j' ≫ f)) (𝟙 S') (Category.id_comp _)
  have sp : s ≫ p = (LN.one (j' ≫ f)).val := pairNS_fst _ _ _ _ _
  have sq : s ≫ q = 𝟙 _ := pairNS_snd _ _ _ _ _
  have unit {a : Spec (.of k) ⟶ S'} (ha : a ≫ j' ≫ f = 𝟙 _) :
      (a ≫ s) ≫ p = (LN.one (𝟙 _)).val := by
    rw [Category.assoc, sp]
    exact congrArg Subtype.val (LN.one_natural _ _ a ha)
  refine ⟨s ⁻¹ᵁ W, ?_, ?_⟩
  · have eq : eS ≫ s =
      pullback.lift (LN.one (𝟙 _)).val eS ((LN.one (𝟙 _)).property.trans heS.symm) :=
      pullback.hom_ext ((unit heS).trans (pullback.lift_fst _ _ _).symm)
        ((Category.assoc _ _ _).trans ((congrArg (eS ≫ ·) sq).trans
          ((Category.comp_id _).trans (pullback.lift_snd _ _ _).symm)))
    change (eS ≫ s) (show Spec (.of k) from IsLocalRing.closedPoint k) ∈ W
    rwa [eq]
  let V := q ⁻¹ᵁ (s ⁻¹ᵁ W)
  let K := SchemeHomOver (𝟙 (Spec (.of k))) (i ≫ f)
  choose e comm fst snd using (fun a : K => equivariant L i LN j' hi a)
  let pieces (a : K) := (e a).hom ⁻¹ᵁ W
  have piece (a : K) : Etale ((pieces a).ι ≫ amap L i j') :=
    translateEtale _ _ hW (e a) _ (comm a)
  have cover : (⨆ a : K, V.ι ⁻¹ᵁ pieces a) = ⊤ := by
    have : JacobsonSpace ↥(pullback (i ≫ f) (j' ≫ f)) :=
      LocallyOfFiniteType.jacobsonSpace (q ≫ j' ≫ f)
    apply top_unique
    intro y _
    obtain ⟨z, ⟨hz, mem⟩, cl⟩ := nonempty_inter_closedPoints
      (Z := closure {V.ι y} ∩ (V : Set _)) ⟨V.ι y, subset_closure rfl, y.property⟩
      (isClosed_closure.isLocallyClosed.inter V.is_open'.isLocallyClosed)
    let x := pointOfClosedPoint (q ≫ j' ≫ f) z cl
    have hx : x ≫ q ≫ j' ≫ f = 𝟙 _ := pointOfClosedPoint_comp _ _ _
    have hn : (x ≫ p) ≫ i ≫ f = 𝟙 _ := by
      rw [Category.assoc, pullback.condition]
      exact hx
    let n : K := ⟨x ≫ p, hn⟩
    let a := LN.inv (𝟙 _) n
    have eq : x ≫ (e a).hom = (x ≫ q) ≫ s := by
      apply pullback.hom_ext
      · refine Eq.trans ?_ (unit ((Category.assoc _ _ _).trans hx)).symm
        rw [Category.assoc, fst, ← Category.assoc, comp_trans LN a _ _ hn]
        have c : constant (𝟙 _) a = a := Subtype.ext (Category.id_comp _)
        rw [c]
        exact congrArg Subtype.val (LN.inv_mul_cancel _ n)
      · rw [Category.assoc, snd, Category.assoc, sq, Category.comp_id]
    have inPiece : z ∈ pieces a := by
      let o : Spec (.of k) := IsLocalRing.closedPoint k
      have xz : x o = z := pointOfClosedPoint_apply (q ≫ j' ≫ f) z cl o
      change (e a).hom z ∈ W
      rw [← xz]
      change (x ≫ (e a).hom) o ∈ W
      rw [eq]
      change x o ∈ V
      rwa [xz]
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨a, (specializes_iff_mem_closure.mpr hz).mem_open (pieces a).isOpen inPiece⟩
  have localSource (P : MorphismProperty Scheme.{u})
      (Q : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop)
      [HasRingHomProperty P Q] : IsZariskiLocalAtSource P := inferInstance
  have : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
    localSource _ RingHom.Etale
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Etale) _ cover]
  intro a
  rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
  have : Etale ((pieces a).ι ≫ amap L i j') := piece a
  infer_instance

end GoodReductionJacobian.RelativeGroupLaw
end

section
namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

/-- A translation on the cover moves the inverse image of the finite set
into the inverse image of the given affine open. Test the inclusion at
residue fields, then descend the translated affine neighbourhood. -/
theorem exists_isAffineOpen_forall_mem_of_forall_mul_mem
    {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB :
      RelativeGroupLaw R g)
    {T : Scheme.{u}} (t₁ : T ⟶ Spec (CommRingCat.of R))
    [IsFinite t₁] [Flat t₁] [LocallyOfFinitePresentation t₁] [Surjective t₁]
    (γ : SchemeHomOver t₁ g) (U : B.Opens) (hU : IsAffineOpen U) (S : Finset B)
    (hS : ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ B) (t : Spec (CommRingCat.of K) ⟶
      T)
      (hx : x ≫ g = t ≫ t₁), x.base (IsLocalRing.closedPoint K) ∈ S →
      (LB.mul (t ≫ t₁) (schemeHomOverComp t rfl γ) ⟨x,
        hx⟩).val.base (IsLocalRing.closedPoint K) ∈ U)
        :
    ∃ V : B.Opens, IsAffineOpen V ∧ ∀ b ∈ S, b ∈ V := by
  obtain ⟨σ, _, eq⟩ := LB.exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul t₁ γ
  let q := pullback.snd t₁ g
  let p := pullback.fst t₁ g
  refine exists_isAffineOpen_forall_mem_of_forall_preimage_mem_of_isFinite_of_flat_of_surjective
    q S _ ((hU.preimage q).preimage σ.hom) ?_
  intro z hz
  let a := (pullback t₁ g).fromSpecResidueField z
  let o : Spec (CommRingCat.of ((pullback t₁ g).residueField z)) := IsLocalRing.closedPoint _
  have ao : a o = z := Scheme.fromSpecResidueField_apply _ _
  have over : (a ≫ q) ≫ g = (a ≫ p) ≫ t₁ := by
    simp only [p, q, Category.assoc, pullback.condition]
  have mem := hS _ (a ≫ q) (a ≫ p) over (show q (a o) ∈ S by rwa [ao])
  have nat := congrArg Subtype.val (LB.mul_natural (p ≫ t₁) ((a ≫ p) ≫ t₁) a
    (Category.assoc _ _ _).symm ⟨p ≫ γ.val, by rw [Category.assoc, γ.property]⟩
    ⟨q, pullback.condition.symm⟩)
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at nat
  change q (σ.hom z) ∈ U
  rw [← ao]
  change (a ≫ σ.hom ≫ pullback.snd t₁ g) o ∈ U
  have pointEq : GoodReductionJacobian.schemeHomOverComp a
      (show a ≫ p ≫ t₁ = (a ≫ p) ≫ t₁ from (Category.assoc _ _ _).symm)
      (⟨p ≫ γ.val, by rw [Category.assoc, γ.property]⟩ : SchemeHomOver (p ≫ t₁) g) =
      GoodReductionJacobian.schemeHomOverComp (a ≫ p) rfl γ :=
    Subtype.ext (Category.assoc _ _ _).symm
  rw [eq, nat, pointEq]
  exact mem

open AlgebraicGeometry.Smooth in
/-- A lift of a special-fibre translation to a finite étale cover gives
an affine neighbourhood downstairs. -/
theorem exists_isAffineOpen_forall_mem_of_isAffineOpen_of_forall_specializes_of_henselianLocalRing
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} [Smooth g] [IsSeparated g] [QuasiCompact g]
    (LB : RelativeGroupLaw R g) (U : B.Opens) (hU₁ : IsAffineOpen U)
    (hU₂ : ∀ b : B, (∀ y : B, y ⤳ b → g.base y = g.base b → y = b) → b ∈ U)
    (S : Finset B) :
    ∃ V : B.Opens, IsAffineOpen V ∧ ∀ b ∈ S, b ∈ V := by
  obtain ⟨W, ⟨x, hx, hx₀⟩, translate⟩ :=
    LB.exists_opens_forall_mul_base_mem_of_forall_specializes_mem U hU₂ S
  obtain ⟨A, _ring, _dom, _dvr, _alg, _finite, _etale, _flat, _local, _hensel, s, _, hs, hw⟩ :=
    exists_finite_etale_dvr_specMap_comp_eq_apply_closedPoint_mem_of_henselianLocalRing
      g W x hx₀ hx
  let π := Spec.map (CommRingCat.ofHom (algebraMap R A))
  have : IsFinite π := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  have : Etale π := HasRingHomProperty.Spec_iff.mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  have : Surjective π := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := A)⟩
  refine LB.exists_isAffineOpen_forall_mem_of_forall_mul_mem π ⟨s, hs⟩ U hU₁ S
    (translate _ hw ?_ A s hs rfl)
  change (s ≫ g) (show Spec (.of A) from IsLocalRing.closedPoint A) = _
  rw [hs]
  exact IsLocalRing.comap_closedPoint (algebraMap R A)

theorem exists_isAffineOpen_forall_mem_of_smooth_of_henselianLocalRing
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} [Smooth g] [IsSeparated g] [QuasiCompact g]
    (LB : RelativeGroupLaw R g) (S : Finset B) :
    ∃ U : B.Opens, IsAffineOpen U ∧ ∀ b ∈ S, b ∈ U := by
  exact (exists_isAffineOpen_forall_mem_of_forall_specializes_of_smooth_of_isDiscreteValuationRing
    g).elim
    fun U hU =>
      LB.exists_isAffineOpen_forall_mem_of_isAffineOpen_of_forall_specializes_of_henselianLocalRing
      U hU.1 hU.2 S

end GoodReductionJacobian.RelativeGroupLaw
end
