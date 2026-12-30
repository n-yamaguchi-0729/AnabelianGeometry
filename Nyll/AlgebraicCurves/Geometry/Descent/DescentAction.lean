/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.CategoryTheory.Sites.Sieves.Presieve
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Tactic.CategoryTheory.Reassoc
public import Mathlib.Tactic.Set

/-! # Transport along a change of base

The first projection is the counit of the slice adjunction. Pulling this
projection back gives the canonical action. For a represented functor the
action is determined by evaluation at the identity.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable {S S' X X' : Scheme.{u}} (s : S' ⟶ S) (G : (Over S)ᵒᵖ ⥤ Type (u + 1))
  (x' : X' ⟶ S') (hX' : ((Over.map s).op ⋙ G).RepresentableBy (Over.mk x'))

namespace DescentAction

/-- The canonical covering projection for an arbitrary scheme over the base. -/
def coverT (T : Over S) : (Over.map s).obj ((Over.pullback s).obj T) ⟶ T :=
  Over.homMk (pullback.fst T.hom s) pullback.condition

theorem counit_app_eq_coverT (T : Over S) : (Over.mapPullbackAdj s).counit.app T = coverT s T := by
  exact Over.mapPullbackAdj_counit_app s T

theorem coverT_comp {T U : Over S} (m : T ⟶ U) :
    coverT s T ≫ m = (Over.map s).map ((Over.pullback s).map m) ≫ coverT s U := by
  simpa only [counit_app_eq_coverT, Functor.comp_map, Functor.id_map] using
    ((Over.mapPullbackAdj s).counit.naturality m).symm

/-- Diagonal section of the relation. -/
def unitMap : X' ⟶ pullback (x' ≫ s) s :=
  pullback.lift (𝟙 _) x' (Category.id_comp _)

theorem unitMap_fst : unitMap s x' ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
theorem unitMap_snd : unitMap s x' ≫ pullback.snd _ _ = x' := pullback.lift_snd _ _ _

/-- Forget the middle base point by base changing the first projection. -/
def flipMap (f : X ⟶ S) : pullback (pullback.snd f s ≫ s) s ⟶ pullback f s :=
  ((Over.pullback s).map (coverT s (Over.mk f))).left

@[reassoc] theorem flipMap_fst (f : X ⟶ S) :
    flipMap s f ≫ pullback.fst f s = pullback.fst _ _ ≫ pullback.fst f s :=
  congrArg (fun a => a.left) (coverT_comp s (coverT s (Over.mk f))).symm

@[reassoc] theorem flipMap_snd (f : X ⟶ S) :
    flipMap s f ≫ pullback.snd f s = pullback.snd _ _ :=
  Over.w ((Over.pullback s).map (coverT s (Over.mk f)))

section

variable {s x'} (a : pullback (x' ≫ s) s ⟶ X') (h : a ≫ x' = pullback.snd _ _)

/-- Base change the proposed transport itself. -/
def actMap : pullback (pullback.snd (x' ≫ s) s ≫ s) s ⟶ pullback (x' ≫ s) s :=
  ((Over.pullback s).map ((Over.map s).map (Over.homMk a h :
    Over.mk (pullback.snd (x' ≫ s) s) ⟶ Over.mk x'))).left

@[reassoc] theorem actMap_fst : actMap a h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a :=
  congrArg (fun r => r.left) (coverT_comp s ((Over.map s).map
    (Over.homMk a h : Over.mk (pullback.snd (x' ≫ s) s) ⟶ Over.mk x'))).symm

theorem actMap_snd : actMap a h ≫ pullback.snd _ _ = pullback.snd _ _ :=
  Over.w ((Over.pullback s).map ((Over.map s).map
    (Over.homMk a h : Over.mk (pullback.snd (x' ≫ s) s) ⟶ Over.mk x')))

end

end DescentAction

/-- Transport of a point to a second lift of its image in the base. -/
structure DescentAction (s : S' ⟶ S) (x' : X' ⟶ S') where
  /-- Transport a point to another lift of its base point. -/
  act : pullback (x' ≫ s) s ⟶ X'
  /-- The transported point lies over the new lift. -/
  act_comp : act ≫ x' = pullback.snd _ _
  /-- Transport along the original lift fixes the point. -/
  unit_act : DescentAction.unitMap s x' ≫ act = 𝟙 _
  /-- Successive transports agree with direct transport. -/
  trans : DescentAction.actMap act act_comp ≫ act = DescentAction.flipMap s (x' ≫ s) ≫ act

namespace DescentAction

/-- Changing the base coordinate leaves the underlying point unchanged. -/
def canonical (f : X ⟶ S) : DescentAction s (pullback.snd f s) where
  act := flipMap s f
  act_comp := flipMap_snd s f
  unit_act := by
    apply pullback.hom_ext
    · rw [Category.assoc, flipMap_fst, ← Category.assoc, unitMap_fst]
    · rw [Category.assoc, flipMap_snd, unitMap_snd, Category.id_comp]
  trans := by
    apply pullback.hom_ext
    · simp only [Category.assoc, flipMap_fst, flipMap_fst_assoc, actMap_fst_assoc]
    · simp only [Category.assoc, flipMap_snd, actMap_snd]

variable (f : X ⟶ S) (e : pullback f s ≅ X') (he : e.hom ≫ x' = pullback.snd f s)

/-- The comparison in the slice over the cover. -/
def eOver : Over.mk (pullback.snd f s) ≅ Over.mk x' := Over.isoMk e he

/-- Compare the two relation spaces by changing the first coordinate. -/
def eRel : pullback (pullback.snd f s ≫ s) s ⟶ pullback (x' ≫ s) s :=
  pullback.map _ _ _ _ e.hom (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, ← Category.assoc, he]) (by rw [Category.comp_id, Category.id_comp])

section

variable {s x'} (A : DescentAction s x')

/-- An effective action is identified with transport on a base change. -/
def Effective : Prop :=
  ∃ (Y : Scheme.{u}) (p : Y ⟶ S) (i : pullback p s ≅ X') (w : i.hom ≫ x' = pullback.snd p s),
    eRel s x' p i w ≫ A.act = flipMap s p ≫ i.hom

/-- Compose two successive transports and retain their two endpoints. -/
private theorem composite {T : Scheme.{u}} (a b : T ⟶ pullback (x' ≫ s) s)
    (h : a ≫ A.act = b ≫ pullback.fst _ _) :
    ∃ k : T ⟶ pullback (x' ≫ s) s, k ≫ pullback.fst _ _ = a ≫ pullback.fst _ _ ∧
      k ≫ pullback.snd _ _ = b ≫ pullback.snd _ _ ∧ k ≫ A.act = b ≫ A.act := by
  have agree : a ≫ pullback.snd (x' ≫ s) s ≫ s = (b ≫ pullback.snd (x' ≫ s) s) ≫ s := by
    calc
      _ = (a ≫ A.act) ≫ x' ≫ s := by rw [Category.assoc, ← Category.assoc A.act, A.act_comp]
      _ = (b ≫ pullback.fst _ _) ≫ x' ≫ s := by rw [h]
      _ = _ := by rw [Category.assoc, pullback.condition, Category.assoc]
  let pair := pullback.lift a (b ≫ pullback.snd _ _) agree
  have step : pair ≫ actMap A.act A.act_comp = b := by
    apply pullback.hom_ext
    · rw [Category.assoc, actMap_fst, pullback.lift_fst_assoc, h]
    · rw [Category.assoc, actMap_snd, pullback.lift_snd]
  refine ⟨pair ≫ flipMap s (x' ≫ s), ?_, ?_, ?_⟩
  · rw [Category.assoc, flipMap_fst, pullback.lift_fst_assoc]
  · rw [Category.assoc, flipMap_snd, pullback.lift_snd]
  · rw [Category.assoc, ← A.trans, ← Category.assoc, step]

/-- Reverse a transport by specifying its source and the old base coordinate. -/
def invol : pullback (x' ≫ s) s ⟶ pullback (x' ≫ s) s :=
  pullback.lift A.act (pullback.fst _ _ ≫ x')
    (by rw [← Category.assoc, A.act_comp, Category.assoc, pullback.condition])

theorem invol_fst : A.invol ≫ pullback.fst _ _ = A.act := pullback.lift_fst _ _ _

theorem reverse : A.invol ≫ A.act = pullback.fst _ _ := by
  obtain ⟨k, first, second, result⟩ :=
    A.composite (𝟙 _) A.invol ((Category.id_comp _).trans A.invol_fst.symm)
  have diagonal : k = pullback.fst (x' ≫ s) s ≫ unitMap s x' := by
    apply pullback.hom_ext
    · rw [first, Category.id_comp, Category.assoc, unitMap_fst, Category.comp_id]
    · rw [second, Category.assoc, unitMap_snd]
      exact pullback.lift_snd _ _ _
  rw [← result, diagonal, Category.assoc, A.unit_act, Category.comp_id]

/-- An arrow of the relation is determined by its two endpoints. -/
theorem hom_ext {T : Scheme.{u}} {a b : T ⟶ pullback (x' ≫ s) s}
    (src : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) (dst : a ≫ A.act = b ≫ A.act) : a = b :=
  pullback.hom_ext src (by rw [← A.act_comp, ← Category.assoc, dst, Category.assoc])

/-- Exchange the endpoints of a descent arrow. -/
def involIso : pullback (x' ≫ s) s ≅ pullback (x' ≫ s) s := by
  have square : A.invol ≫ A.invol = 𝟙 _ := by
    apply A.hom_ext
    · rw [Category.assoc, invol_fst, reverse, Category.id_comp]
    · rw [Category.assoc, reverse, invol_fst, Category.id_comp]
  exact ⟨A.invol, A.invol, square, square⟩

theorem equivalence (T : Scheme.{u}) :
    _root_.Equivalence fun a b : T ⟶ X' =>
      ∃ k : T ⟶ pullback (x' ≫ s) s, k ≫ pullback.fst _ _ = a ∧ k ≫ A.act = b := by
  constructor
  · intro a
    exact ⟨a ≫ unitMap s x', by rw [Category.assoc, unitMap_fst, Category.comp_id],
      by rw [Category.assoc, A.unit_act, Category.comp_id]⟩
  · rintro _ _ ⟨k, rfl, rfl⟩
    exact ⟨k ≫ A.invol, by rw [Category.assoc, invol_fst], by rw [Category.assoc, reverse]⟩
  · rintro _ _ _ ⟨a, rfl, rfl⟩ ⟨b, middle, rfl⟩
    obtain ⟨k, src, _, dst⟩ := A.composite a b middle.symm
    exact ⟨k, src, dst⟩

end


/-- The transport representing the restriction of the universal point. -/
def repActOver : Over.mk (pullback.snd (x' ≫ s) s) ⟶ Over.mk x' :=
  hX'.homEquiv.symm (G.map (coverT s ((Over.map s).obj (Over.mk x'))).op
    (hX'.homEquiv (𝟙 _)))

/-- Descent action induced by the representing object. -/
def repAct : pullback (x' ≫ s) s ⟶ X' := (repActOver s G x' hX').left

private theorem transportClass {V : Over S'}
    (b : V ⟶ Over.mk (pullback.snd (x' ≫ s) s)) :
    hX'.homEquiv (b ≫ repActOver s G x' hX') =
      G.map ((Over.map s).map b ≫ coverT s ((Over.map s).obj (Over.mk x'))).op
        (hX'.homEquiv (𝟙 _)) := by
  rw [hX'.homEquiv_comp, repActOver, Equiv.apply_symm_apply, op_comp, G.map_comp] ; rfl

private theorem transportUniversal :
    G.map ((Over.map s).map (repActOver s G x' hX')).op (hX'.homEquiv (𝟙 _)) =
      G.map (coverT s ((Over.map s).obj (Over.mk x'))).op (hX'.homEquiv (𝟙 _)) := by
  have eq := hX'.homEquiv_comp (repActOver s G x' hX') (𝟙 _)
  rw [Category.comp_id] at eq
  refine eq.symm.trans ?_
  rw [repActOver, Equiv.apply_symm_apply]

/-- The slice counit is natural, so evaluating at the universal point
turns both iterated transports into the same restriction. -/
def ofRepresentableBy : DescentAction s x' where
  act := repAct s G x' hX'
  act_comp := Over.w (repActOver s G x' hX')
  unit_act := by
    let diag : Over.mk x' ⟶ Over.mk (pullback.snd (x' ≫ s) s) :=
      Over.homMk (unitMap s x') (unitMap_snd s x')
    have split : (Over.map s).map diag ≫ coverT s ((Over.map s).obj (Over.mk x')) = 𝟙 _ := by
      ext
      exact unitMap_fst s x'
    have law : diag ≫ repActOver s G x' hX' = 𝟙 _ := by
      apply hX'.homEquiv.injective
      rw [transportClass, split, op_id, G.map_id, types_id_apply]
      rfl
    exact congrArg (fun a => a.left) law
  trans := by
    let α := (Over.map s).map (repActOver s G x' hX')
    let π := coverT s ((Over.map s).obj (Over.mk x'))
    have law : (Over.pullback s).map α ≫ repActOver s G x' hX' =
        (Over.pullback s).map π ≫ repActOver s G x' hX' := by
      apply hX'.homEquiv.injective
      rw [transportClass, transportClass, ← coverT_comp s α, ← coverT_comp s π,
        op_comp, op_comp, G.map_comp, G.map_comp, types_comp_apply, types_comp_apply]
      exact congrArg (G.map (coverT s _).op) (transportUniversal s G x' hX')
    exact congrArg (fun a => a.left) law

/-- Universal section on the actual base change. -/
def univBC : G.obj (op ((Over.map s).obj (Over.mk (pullback.snd f s)))) :=
  hX'.homEquiv (eOver s x' f e he).hom

/-- Compare two lifts by transporting the first one to the base coordinate of the second. -/
theorem univBC_compatible
    (hc : eRel s x' f e he ≫ repAct s G x' hX' = (canonical s f).act ≫ e.hom)
    {Z : Over S} (a b : Z ⟶ (Over.map s).obj (Over.mk (pullback.snd f s)))
    (same : a ≫ coverT s (Over.mk f) = b ≫ coverT s (Over.mk f)) :
    G.map a.op (univBC s G x' hX' f e he) = G.map b.op (univBC s G x' hX' f e he) := by
  let base := b.left ≫ pullback.snd f s
  have w : a.left ≫ pullback.snd f s ≫ s = base ≫ s :=
    (Over.w a).trans ((Over.w b).symm.trans (Category.assoc _ _ _).symm)
  let pair := pullback.lift a.left base w
  have moved : pair ≫ flipMap s f = b.left := by
    apply pullback.hom_ext
    · rw [Category.assoc, flipMap_fst, pullback.lift_fst_assoc]
      exact congrArg (fun k => k.left) same
    · rw [Category.assoc, flipMap_snd, pullback.lift_snd]
  let E := (Over.map s).map (eOver s x' f e he).hom
  let r : Z ⟶ (Over.map s).obj (Over.mk (pullback.snd (x' ≫ s) s)) :=
    Over.homMk (pair ≫ eRel s x' f e he) (by
      have snd : eRel s x' f e he ≫ pullback.snd _ _ = pullback.snd _ _ :=
        (pullback.lift_snd _ _ _).trans (Category.comp_id _)
      change (pair ≫ eRel s x' f e he) ≫ pullback.snd _ _ ≫ s = Z.hom
      rw [← Category.assoc, Category.assoc pair, snd, pullback.lift_snd]
      exact (Category.assoc _ _ _).trans (Over.w b))
  have first : a ≫ E = r ≫ coverT s ((Over.map s).obj (Over.mk x')) := by
    ext
    change a.left ≫ e.hom = (pair ≫ eRel s x' f e he) ≫ pullback.fst _ _
    have fst : eRel s x' f e he ≫ pullback.fst _ _ = pullback.fst _ _ ≫ e.hom :=
      pullback.lift_fst _ _ _
    rw [Category.assoc, fst, pullback.lift_fst_assoc]
  have second : b ≫ E = r ≫ (Over.map s).map (repActOver s G x' hX') := by
    ext
    change b.left ≫ e.hom = (pair ≫ eRel s x' f e he) ≫ repAct s G x' hX'
    rw [Category.assoc, hc]
    exact (congrArg (· ≫ e.hom) moved.symm).trans (Category.assoc _ _ _)
  have value : univBC s G x' hX' f e he = G.map E.op (hX'.homEquiv (𝟙 _)) := by
    have eq := hX'.homEquiv_comp (eOver s x' f e he).hom (𝟙 _)
    rw [Category.comp_id] at eq
    exact eq
  rw [value, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
    first, second, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
    transportUniversal]

end DescentAction

end AlgebraicGeometry

end
