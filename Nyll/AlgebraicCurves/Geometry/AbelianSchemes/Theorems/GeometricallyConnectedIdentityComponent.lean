/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawEqMemIrreducibleComponents
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.IdentitySubgroup
import StacksFrontier.Topology.Noetherian.LocallyConnected

/-! # The Stacks identity subgroup and its rational cosets -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra TopologicalSpace
open scoped CategoryTheory.MonObj

namespace GoodReductionJacobian.RelativeGroupLaw

section

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (.of k)}
    (L : RelativeGroupLaw k f)

local notation "pt" => 𝟙 (Spec (CommRingCat.of k))
local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

/-- On rational points it suffices to select representatives of the components
actually met. Translation is used only as a continuous map. -/
private theorem rationalRepresentatives [IsNoetherian G]
    {H : Scheme.{u}} (i : H ⟶ G) [IsOpenImmersion i]
    (hi : Set.range i = connectedComponent ((L.one pt).val (IsLocalRing.closedPoint k))) :
    ∃ S : Set (SchemeHomOver pt f), S.Finite ∧
      ∀ x : SchemeHomOver pt f, ∃ s ∈ S, ∃ a : SchemeHomOver pt (i ≫ f),
        x = L.mul pt s (a ⊚ (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) := by
  classical
  let u := IsLocalRing.closedPoint k
  let c (x : SchemeHomOver pt f) := ConnectedComponents.mk (x.val u)
  let : Finite (ConnectedComponents G) := NoetherianSpace.finite_connectedComponents G
  let rep : Set.range c → SchemeHomOver pt f := fun j => Classical.choose j.property
  refine ⟨Set.range rep, Set.finite_range rep, fun x => ?_⟩
  let j : Set.range c := ⟨c x, x, rfl⟩
  let s := rep j
  have same : c x = c s := (Classical.choose_spec j.property).symm
  let v := L.inv pt s
  let a : SchemeHomOver f pt := ⟨f, Category.comp_id _⟩
  let tr := L.mul f (a ⊚ v) (schemeHomOverId f)
  have ev (y : SchemeHomOver pt f) : tr.val (y.val u) = (L.mul pt v y).val u := by
    have h : y ⊚ a = schemeHomOverId pt := Subtype.ext y.property
    have e := L.pointEval_mul y (a ⊚ v) (schemeHomOverId f)
    rw [← schemeHomOverComp_assoc, h, schemeHomOverComp_id_left,
      schemeHomOverComp_id_right] at e
    exact congrArg (fun z => z.val u) e
  let d := L.mul pt v x
  have mem : Set.range d.val ⊆ Set.range i := by
    rintro _ ⟨y, rfl⟩
    have hy : y = u := Subsingleton.elim _ _
    have h := tr.val.continuous.image_connectedComponent_subset (s.val u)
      ⟨x.val u, ConnectedComponents.coe_eq_coe'.mp same, rfl⟩
    rw [ev, ev, show L.mul pt v s = L.one pt from L.inv_mul_cancel pt s] at h
    rw [hi, hy]
    exact h
  let w := IsOpenImmersion.lift i d.val mem
  have hw : w ≫ i = d.val := IsOpenImmersion.lift_fac _ _ _
  let z : SchemeHomOver pt (i ≫ f) := ⟨w, by rw [← Category.assoc, hw, d.property]⟩
  refine ⟨s, ⟨j, rfl⟩, z, ?_⟩
  have hz : z ⊚ (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = d := Subtype.ext hw
  rw [hz]
  let := L.pointGroup pt
  exact (mul_inv_cancel_left s x).symm

/-- The pullback of a clopen geometrically connected component is connected.
It contains the new unit by naturality of the base change comparison. -/
private theorem componentPreimage {H : Scheme.{u}} (i : H ⟶ G)
    [IsOpenImmersion i] [IsClosedImmersion i] [GeometricallyConnected (i ≫ f)]
    (hi : Set.range i = connectedComponent ((L.one pt).val (IsLocalRing.closedPoint k)))
    {K : Type u} [Field K] (t : Spec (.of K) ⟶ Spec (.of k)) :
    pullback.fst f t ⁻¹' Set.range i =
      connectedComponent (((L.baseChange t).one (𝟙 (Spec (.of K)))).val
        (IsLocalRing.closedPoint K)) := by
  let b := pullback.fst f t
  have openClosed : IsClopen (b ⁻¹' Set.range i) :=
    (show IsClopen (Set.range i) from
      ⟨i.isClosedMap.isClosed_range, i.isOpenMap.isOpen_range⟩).preimage b.continuous
  have conn : _root_.IsPreconnected (b ⁻¹' Set.range i) := by
    have : ConnectedSpace ↥(Limits.pullback i b) :=
      (pullbackRightPullbackFstIso f t i).hom.homeomorph.connectedSpace_iff.mpr inferInstance
    rw [← Scheme.Pullback.range_snd]
    exact isPreconnected_range (pullback.snd i b).continuous
  suffices mem : ((L.baseChange t).one (𝟙 (Spec (.of K)))).val (IsLocalRing.closedPoint K) ∈
      b ⁻¹' Set.range i from
    (conn.subset_connectedComponent mem).antisymm (openClosed.connectedComponent_subset mem)
  have e : ((L.baseChange t).one (𝟙 (Spec (.of K)))).val ≫ b =
      (𝟙 _ ≫ t) ≫ (L.one pt).val :=
    congrArg Subtype.val ((baseChangePointToBase_one t L (𝟙 _)).trans
      (L.one_natural pt _ _ (Category.comp_id _)).symm)
  erw [Set.mem_preimage, ← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply, hi]
  rw [Subsingleton.elim ((𝟙 _ ≫ t) (IsLocalRing.closedPoint K)) (IsLocalRing.closedPoint k)]
  exact mem_connectedComponent

/-- Transport a subgroup inclusion in the slice to its pointwise group law. -/
private theorem lawOnSubgroup :
    let := L.grpObjOverMk
    ∀ (K : ClosedSubgroupScheme (Grp.mk (Over.mk f))),
      ∃ M : RelativeGroupLaw k (K.ι.hom.hom.left ≫ f),
        M.IsHom L ⟨K.ι.hom.hom.left, rfl⟩ := by
  intro _inst K
  let i := K.ι.hom.hom
  suffices aux : ∀ (p : K.carrier.X.left ⟶ Spec (.of k)) (hp : i.left ≫ f = p),
      ∃ M : RelativeGroupLaw k p, M.IsHom L ⟨i.left, hp⟩ from aux _ rfl
  intro p hp
  have e : p = K.carrier.X.hom := hp.symm.trans (Over.w i)
  subst e
  let : GrpObj (Over.mk K.carrier.X.hom) := K.carrier.grp
  refine ⟨relativeGroupLawOfGrpObj k _, ?_⟩
  intro T t x y
  let u : Over.mk t ⟶ K.carrier.X := schemeHomOverToOverHom x
  let v : Over.mk t ⟶ K.carrier.X := schemeHomOverToOverHom y
  have map := MonObj.mul_comp u v K.ι.hom.hom
  exact (congrArg (overHomEquivSchemeHomOver (Over.mk t) f) map).trans
    (L.overHomEquivSchemeHomOver_mul (Over.mk t) (u ≫ i) (v ≫ i))

end

theorem exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent
    (k : Type u) [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f) :
    ∃ (G₀ : Scheme.{u}) (i : G₀ ⟶ G) (L₀ : RelativeGroupLaw k (i ≫ f)),
      IsOpenImmersion i ∧ IsClosedImmersion i ∧ IrreducibleSpace G₀ ∧
      GeometricallyIrreducible (i ≫ f) ∧ GeometricallyConnected (i ≫ f) ∧
      Set.range i =
        connectedComponent ((L.one (𝟙 (Spec (CommRingCat.of k)))).val (IsLocalRing.closedPoint k)) ∧
      (∀ (K : Type u) [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)),
        pullback.fst f t ⁻¹' Set.range i =
          connectedComponent
            (((L.baseChange t).one (𝟙 (Spec (CommRingCat.of K)))).val
              (IsLocalRing.closedPoint K))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (L₀.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      (L.IsCommutative → L₀.IsCommutative) ∧
      ∃ S : Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f), S.Finite ∧
        ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
          ∃ s ∈ S, ∃ a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f),
            x = L.mul (𝟙 (Spec (CommRingCat.of k))) s
              (NeronModelInfra.schemeHomOverComp a (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) := by
  have : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian G := ⟨⟩
  let := L.grpObjOverMk
  let B := Grp.mk (Over.mk f)
  let K := identityComponent k B
  let i : K.carrier.X.left ⟶ G := K.ι.hom.hom.left
  have : IsClosedImmersion i := K.isClosedImmersion
  have : Flat i := identityComponent_flat k B
  have : IsOpenImmersion i := IsOpenImmersion.of_flat_of_mono i
  have base : i ≫ f = K.carrier.X.hom := Over.w K.ι.hom.hom
  have irr : GeometricallyIrreducible (i ≫ f) :=
    base.symm ▸ identityComponent_geometricallyIrreducible k B
  have conn := GeometricallyIrreducible.geometricallyConnected (i ≫ f)
  have range : Set.range i =
      connectedComponent ((L.one (𝟙 (Spec (.of k)))).val (IsLocalRing.closedPoint k)) := by
    refine (identityComponent_range k B).trans (congrArg connectedComponent ?_)
    have e : (η[Over.mk f]).left = (L.one (𝟙 (Spec (.of k)))).val :=
      congrArg Subtype.val L.grpObjOverMk_one_eq
    unfold identityPoint
    change (η[Over.mk f]).left _ = _
    rw [e]
    apply congrArg (fun x : Spec (CommRingCat.of k) => (L.one (𝟙 (Spec (.of k)))).val x)
    exact Subsingleton.elim _ _
  obtain ⟨M, hm⟩ := L.lawOnSubgroup K
  refine ⟨_, i, M, inferInstance, inferInstance,
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton (i ≫ f), irr, conn, range,
    fun _ _ t => L.componentPreimage i range t, hm, ?_, L.rationalRepresentatives i range⟩
  intro comm T t x y
  apply Subtype.ext
  apply (cancel_mono i).mp
  exact congrArg Subtype.val ((hm t x y).trans ((comm t _ _).trans (hm t y x).symm))

end GoodReductionJacobian.RelativeGroupLaw
