module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.SchemeTheory.Modules.Descent.ToDescentDataMapBijective
public import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-! # Transport of canonical descent along a pullback

First compare overlap arrows in an abstract fibre using pullHom_hom. The
components of Mathlib's base-change isomorphism commute with these arrows.
After cancelling the target comparison, specialize the result to modules.
-/

@[expose] public section

universe t u

section

universe t' v v' u'

open CategoryTheory Opposite CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor.DescentComparison

/-- Pulling a descent overlap through two genuinely commuting squares gives
the overlap of the existing pullFunctor, conjugated by its square components. -/
private theorem pullback_overlap_square
    {C : Type u} [Category.{v} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})
    {ι : Type t} {ι' : Type t'} {S S' : C}
    {X : ι → C} {X' : ι' → C}
    (f : ∀ i, X i ⟶ S) (f' : ∀ j, X' j ⟶ S')
    (p : S' ⟶ S) (α : ι' → ι) (p' : ∀ j, X' j ⟶ X (α j))
    (w : ∀ j, p' j ≫ f (α j) = f' j ≫ p)
    (D : F.DescentData f)
    {Y V : C} (d : Y ⟶ S) (m : V ⟶ S') (s : V ⟶ Y)
    (i j : ι') (a₁ : Y ⟶ X (α i)) (a₂ : Y ⟶ X (α j))
    (r₁ : V ⟶ X' i) (r₂ : V ⟶ X' j)
    (e₁ : a₁ ≫ f (α i) = d) (e₂ : a₂ ≫ f (α j) = d)
    (G₁ : r₁ ≫ f' i = m) (G₂ : r₂ ≫ f' j = m)
    (E₁ : s ≫ a₁ = r₁ ≫ p' i) (E₂ : s ≫ a₂ = r₂ ≫ p' j)
    (hq : s ≫ d = m ≫ p) :
    let P := (Pseudofunctor.DescentData.pullFunctor F
      (f := f) (f' := f') (p := p) (p' := p') (α := α) w).obj D
    let C₁ := (Cat.Hom.toNatIso
      (F.isoMapOfCommSq (CommSq.mk E₁).op.toLoc)).symm.app (D.obj (α i))
    let C₂ := (Cat.Hom.toNatIso
      (F.isoMapOfCommSq (CommSq.mk E₂).op.toLoc)).symm.app (D.obj (α j))
    (F.map s.op.toLoc).toFunctor.map (D.hom d a₁ a₂ e₁ e₂) ≫ C₂.hom =
      C₁.hom ≫ P.hom m r₁ r₂ G₁ G₂ := by
  intro P C₁ C₂
  let A₁ := (Cat.Hom.toNatIso (F.mapComp' a₁.op.toLoc s.op.toLoc
    (r₁ ≫ p' i).op.toLoc (by rw [← E₁]; rfl))).symm.app (D.obj (α i))
  let A₂ := (Cat.Hom.toNatIso (F.mapComp' a₂.op.toLoc s.op.toLoc
    (r₂ ≫ p' j).op.toLoc (by rw [← E₂]; rfl))).symm.app (D.obj (α j))
  let B₁ := (Cat.Hom.toNatIso (F.mapComp' (p' i).op.toLoc r₁.op.toLoc
    (r₁ ≫ p' i).op.toLoc rfl)).symm.app (D.obj (α i))
  let B₂ := (Cat.Hom.toNatIso (F.mapComp' (p' j).op.toLoc r₂.op.toLoc
    (r₂ ≫ p' j).op.toLoc rfl)).symm.app (D.obj (α j))
  let N := (F.map s.op.toLoc).toFunctor.map (D.hom d a₁ a₂ e₁ e₂)
  have k₁ : (r₁ ≫ p' i) ≫ f (α i) = m ≫ p := by
    rw [Category.assoc, w i, ← Category.assoc, G₁]
  have k₂ : (r₂ ≫ p' j) ≫ f (α j) = m ≫ p := by
    rw [Category.assoc, w j, ← Category.assoc, G₂]
  have hC₁ : C₁ = A₁ ≪≫ B₁.symm := by
    apply Iso.ext
    change (F.isoMapOfCommSq (CommSq.mk E₁).op.toLoc).inv.toNatTrans.app
        (D.obj (α i)) = A₁.hom ≫ B₁.inv
    rw [F.isoMapOfCommSq_eq (CommSq.mk E₁).op.toLoc (r₁ ≫ p' i).op.toLoc rfl]
    rfl
  have hC₂ : C₂ = A₂ ≪≫ B₂.symm := by
    apply Iso.ext
    change (F.isoMapOfCommSq (CommSq.mk E₂).op.toLoc).inv.toNatTrans.app
        (D.obj (α j)) = A₂.hom ≫ B₂.inv
    rw [F.isoMapOfCommSq_eq (CommSq.mk E₂).op.toLoc (r₂ ≫ p' j).op.toLoc rfl]
    rfl
  have hD : A₁.inv ≫ N ≫ A₂.hom =
      D.hom (m ≫ p) (r₁ ≫ p' i) (r₂ ≫ p' j) k₁ k₂ := by
    exact D.pullHom_hom (i₁ := α i) (i₂ := α j)
      s d (m ≫ p) hq a₁ a₂ e₁ e₂ (r₁ ≫ p' i) (r₂ ≫ p' j) E₁ E₂
  have hproj : P.hom m r₁ r₂ G₁ G₂ =
      Pseudofunctor.DescentData.pullFunctorObjHom
        (F := F) (f := f) (f' := f') (p := p) (p' := p') (α := α)
        w D m r₁ r₂ G₁ G₂ := by
    dsimp only [P, Pseudofunctor.DescentData.pullFunctor,
      Pseudofunctor.DescentData.pullFunctorObj]
    simp only [G₁]
  have hPraw := Pseudofunctor.DescentData.pullFunctorObjHom_eq
    (F := F) (f := f) (f' := f') (p := p) (p' := p') (α := α)
    w D (j₁ := i) (j₂ := j) m r₁ r₂
    (m ≫ p) (r₁ ≫ p' i) (r₂ ≫ p' j) G₁ G₂ rfl rfl rfl
  have hP := hproj.trans hPraw
  rw [← hD] at hP
  change N ≫ C₂.hom = C₁.hom ≫ P.hom m r₁ r₂ G₁ G₂
  rw [hC₁, hC₂, hP]
  change N ≫ (A₂.hom ≫ B₂.inv) =
    (A₁.hom ≫ B₁.inv) ≫ (B₁.hom ≫ ((A₁.inv ≫ N ≫ A₂.hom) ≫ B₂.inv))
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

private theorem compareLegs
    {C : Type u} [Category.{v} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})
    {ι : Type t} {S S' : C} {X X' : ι → C}
    (f : ∀ i, X i ⟶ S) (f' : ∀ i, X' i ⟶ S')
    (p : S' ⟶ S) (p' : ∀ i, X' i ⟶ X i)
    (w : ∀ i, p' i ≫ f i = f' i ≫ p)
    (M : F.obj (.mk (op S)))
    {Y V : C} (d : Y ⟶ S) (m : V ⟶ S') (s : V ⟶ Y)
    (i j : ι) (a₁ : Y ⟶ X i) (a₂ : Y ⟶ X j)
    (r₁ : V ⟶ X' i) (r₂ : V ⟶ X' j)
    (e₁ : a₁ ≫ f i = d) (e₂ : a₂ ≫ f j = d)
    (G₁ : r₁ ≫ f' i = m) (G₂ : r₂ ≫ f' j = m)
    (E₁ : s ≫ a₁ = r₁ ≫ p' i) (E₂ : s ≫ a₂ = r₂ ≫ p' j)
    (hq : s ≫ d = m ≫ p) :
    let N :
        (F.map a₁.op.toLoc ≫ F.map s.op.toLoc).toFunctor.obj
            ((F.map (f i).op.toLoc).toFunctor.obj M) ⟶
          (F.map a₂.op.toLoc ≫ F.map s.op.toLoc).toFunctor.obj
            ((F.map (f j).op.toLoc).toFunctor.obj M) :=
      (F.map s.op.toLoc).toFunctor.map
        ((F.mapComp' (f i).op.toLoc a₁.op.toLoc d.op.toLoc
          (by rw [← e₁]; rfl)).inv.toNatTrans.app M ≫
         (F.mapComp' (f j).op.toLoc a₂.op.toLoc d.op.toLoc
          (by rw [← e₂]; rfl)).hom.toNatTrans.app M)
    let C₁ := (Cat.Hom.toNatIso
      (F.isoMapOfCommSq (CommSq.mk E₁).op.toLoc)).symm.app
        ((F.map (f i).op.toLoc).toFunctor.obj M)
    let C₂ := (Cat.Hom.toNatIso
      (F.isoMapOfCommSq (CommSq.mk E₂).op.toLoc)).symm.app
        ((F.map (f j).op.toLoc).toFunctor.obj M)
    let K₁ := (Cat.Hom.toNatIso
      (F.isoMapOfCommSq (CommSq.mk (w i)).op.toLoc)).symm.app M
    let K₂ := (Cat.Hom.toNatIso
      (F.isoMapOfCommSq (CommSq.mk (w j)).op.toLoc)).symm.app M
    let T₁ := (Cat.Hom.toNatIso (F.mapComp' (f' i).op.toLoc r₁.op.toLoc
      m.op.toLoc (by rw [← G₁]; rfl))).symm.app
        ((F.map p.op.toLoc).toFunctor.obj M)
    let T₂ := (Cat.Hom.toNatIso (F.mapComp' (f' j).op.toLoc r₂.op.toLoc
      m.op.toLoc (by rw [← G₂]; rfl))).symm.app
        ((F.map p.op.toLoc).toFunctor.obj M)
    N ≫ (C₂ ≪≫ (F.map r₂.op.toLoc).toFunctor.mapIso K₂ ≪≫ T₂).hom =
      (C₁ ≪≫ (F.map r₁.op.toLoc).toFunctor.mapIso K₁ ≪≫ T₁).hom := by
  intro N C₁ C₂ K₁ K₂ T₁ T₂
  let D : F.DescentData f := (F.toDescentData f).obj M
  let P : F.DescentData f' :=
    (Pseudofunctor.DescentData.pullFunctor F (f := f) (f' := f')
      (p := p) (p' := p') (α := (fun k : ι => k)) w).obj D
  let Z := (F.map p.op.toLoc).toFunctor.obj M
  let D' : F.DescentData f' := (F.toDescentData f').obj Z
  let κ : F.toDescentData f ⋙
      Pseudofunctor.DescentData.pullFunctor F (f := f) (f' := f')
        (p := p) (p' := p') (α := (fun k : ι => k)) w ≅
      (F.map p.op.toLoc).toFunctor ⋙ F.toDescentData f' :=
    Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso F
      (f := f) (f' := f') (p := p) (p' := p') (α := (fun k : ι => k)) w
  let φ : P ⟶ D' := κ.hom.app M
  have hcomm :
      (F.map r₁.op.toLoc).toFunctor.map K₁.hom ≫ D'.hom m r₁ r₂ G₁ G₂ =
        P.hom m r₁ r₂ G₁ G₂ ≫ (F.map r₂.op.toLoc).toFunctor.map K₂.hom :=
    φ.comm (i₁ := i) (i₂ := j) m r₁ r₂ G₁ G₂
  have source : N ≫ C₂.hom = C₁.hom ≫ P.hom m r₁ r₂ G₁ G₂ :=
    pullback_overlap_square F f f' p _root_.id p' w D d m s i j
      a₁ a₂ r₁ r₂ e₁ e₂ G₁ G₂ E₁ E₂ hq
  have target : D'.hom m r₁ r₂ G₁ G₂ ≫ T₂.hom = T₁.hom := by
    change (T₁.hom ≫ T₂.inv) ≫ T₂.hom = T₁.hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change N ≫ (C₂.hom ≫ (F.map r₂.op.toLoc).toFunctor.map K₂.hom ≫ T₂.hom) =
    C₁.hom ≫ (F.map r₁.op.toLoc).toFunctor.map K₁.hom ≫ T₁.hom
  erw [← Category.assoc N, source, Category.assoc, ← Category.assoc (P.hom m r₁ r₂ G₁ G₂),
    ← hcomm, Category.assoc ((F.map r₁.op.toLoc).toFunctor.map K₁.hom), target]

end CategoryTheory.Pseudofunctor.DescentComparison

end

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_toDescentData_map_bijective_of_openCover.AlgebraicGeometry.Scheme.Modules.HomZar

namespace AlgebraicCurves.Geometry.Sheaves.DescentComparison

private theorem mdl_map_toFunctor {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Mdl.map f.op.toLoc).toFunctor = Scheme.Modules.pullback f :=
  rfl

/-- The prescribed canonical transition, with native module objects fixed
before any geometric pullback schemes are substituted. -/
noncomputable def canonicalTransition
    {S X₁ X₂ Y : Scheme.{u}}
    (q₁ : X₁ ⟶ S) (q₂ : X₂ ⟶ S) (d : Y ⟶ S)
    (a₁ : Y ⟶ X₁) (a₂ : Y ⟶ X₂)
    (e₁ : a₁ ≫ q₁ = d) (e₂ : a₂ ≫ q₂ = d) (L : S.Modules) :
    (Scheme.Modules.pullback a₁).obj ((Scheme.Modules.pullback q₁).obj L) ⟶
      (Scheme.Modules.pullback a₂).obj ((Scheme.Modules.pullback q₂).obj L) :=
  (Mdl.mapComp' q₁.op.toLoc a₁.op.toLoc d.op.toLoc
    (by rw [← e₁]; rfl)).inv.toNatTrans.app L ≫
  (Mdl.mapComp' q₂.op.toLoc a₂.op.toLoc d.op.toLoc
    (by rw [← e₂]; rfl)).hom.toNatTrans.app L

/-- The native canonical transition is the original four-factor transition. -/
theorem canonicalTransition_eq_fourfold
    {S X₁ X₂ Y : Scheme.{u}}
    (q₁ : X₁ ⟶ S) (q₂ : X₂ ⟶ S) (d : Y ⟶ S)
    (a₁ : Y ⟶ X₁) (a₂ : Y ⟶ X₂)
    (e₁ : a₁ ≫ q₁ = d) (e₂ : a₂ ≫ q₂ = d) (L : S.Modules) :
    canonicalTransition q₁ q₂ d a₁ a₂ e₁ e₂ L =
      (Scheme.Modules.pullbackComp a₁ q₁).hom.app L ≫
      (Scheme.Modules.pullbackCongr e₁).hom.app L ≫
      (Scheme.Modules.pullbackCongr e₂.symm).hom.app L ≫
      (Scheme.Modules.pullbackComp a₂ q₂).inv.app L := by
  have ha := Mdl_mapComp'_inv_app a₁ q₁ L d e₁
  have hb := Mdl_mapComp'_hom_app a₂ q₂ L d e₂
  have hab := congrArg₂
    (fun (x : (Scheme.Modules.pullback a₁).obj ((Scheme.Modules.pullback q₁).obj L) ⟶
        (Scheme.Modules.pullback d).obj L)
      (y : (Scheme.Modules.pullback d).obj L ⟶
        (Scheme.Modules.pullback a₂).obj ((Scheme.Modules.pullback q₂).obj L)) => x ≫ y) ha hb
  exact hab.trans (Category.assoc _ _ _)

/-- Identify the prescribed square component in a fixed native module category. -/
theorem square_component_eq
    {W X Y Z : Scheme.{u}} (f : W ⟶ X) (g : X ⟶ Z)
    (h : W ⟶ Y) (k : Y ⟶ Z) (e : f ≫ g = h ≫ k) (L : Z.Modules) :
    Eq (α := (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj L) ≅
      (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback k).obj L))
      ((Cat.Hom.toNatIso (Mdl.isoMapOfCommSq (CommSq.mk e).op.toLoc)).symm.app L)
      ((Scheme.Modules.pullbackComp f g ≪≫ Scheme.Modules.pullbackCongr e ≪≫
        (Scheme.Modules.pullbackComp h k).symm).app L) := by
  apply Iso.ext
  have hc :
      (Mdl.isoMapOfCommSq (CommSq.mk e).op.toLoc).inv.toNatTrans.app L =
        (Mdl.mapComp' g.op.toLoc f.op.toLoc (h ≫ k).op.toLoc
          (by rw [← e]; rfl)).inv.toNatTrans.app L ≫
        (Mdl.mapComp' k.op.toLoc h.op.toLoc (h ≫ k).op.toLoc rfl).hom.toNatTrans.app L := by
    rw [Mdl.isoMapOfCommSq_eq (CommSq.mk e).op.toLoc (h ≫ k).op.toLoc rfl]
    rfl
  have ha := Mdl_mapComp'_inv_app f g L (h ≫ k) e
  have hb := Mdl_mapComp'_hom_app h k L (h ≫ k) rfl
  have hb' : (Mdl.mapComp' k.op.toLoc h.op.toLoc (h ≫ k).op.toLoc rfl).hom.toNatTrans.app L =
      (Scheme.Modules.pullbackComp h k).inv.app L :=
    hb.trans (Category.id_comp _)
  have hab := congrArg₂
    (fun (x : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj L) ⟶
        (Scheme.Modules.pullback (h ≫ k)).obj L)
      (y : (Scheme.Modules.pullback (h ≫ k)).obj L ⟶
        (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback k).obj L)) => x ≫ y) ha hb'
  exact hc.trans (hab.trans (Category.assoc _ _ _))

/-- Identify the prescribed composition component in the native module category. -/
theorem composition_component_eq
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (m : X ⟶ Z) (e : f ≫ g = m) (L : Z.Modules) :
    Eq (α := (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj L) ≅
      (Scheme.Modules.pullback m).obj L)
      ((Cat.Hom.toNatIso (Mdl.mapComp' g.op.toLoc f.op.toLoc m.op.toLoc
        (by rw [← e]; rfl))).symm.app L)
      ((Scheme.Modules.pullbackComp f g ≪≫ Scheme.Modules.pullbackCongr e).app L) := by
  apply Iso.ext
  exact Mdl_mapComp'_inv_app f g L m e

theorem canonical_pullback_leg_relation
    {ι : Type t} {S S' : Scheme.{u}} {X X' : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) (f' : ∀ i, X' i ⟶ S')
    (p : S' ⟶ S) (p' : ∀ i, X' i ⟶ X i)
    (w : ∀ i, p' i ≫ f i = f' i ≫ p)
    (M : S.Modules)
    {Y V : Scheme.{u}} (d : Y ⟶ S) (m : V ⟶ S') (s : V ⟶ Y)
    (i j : ι) (a₁ : Y ⟶ X i) (a₂ : Y ⟶ X j)
    (r₁ : V ⟶ X' i) (r₂ : V ⟶ X' j)
    (e₁ : a₁ ≫ f i = d) (e₂ : a₂ ≫ f j = d)
    (G₁ : r₁ ≫ f' i = m) (G₂ : r₂ ≫ f' j = m)
    (E₁ : s ≫ a₁ = r₁ ≫ p' i) (E₂ : s ≫ a₂ = r₂ ≫ p' j)
    (hq : s ≫ d = m ≫ p) :
    let N :
        (Scheme.Modules.pullback s).obj
            ((Scheme.Modules.pullback a₁).obj ((Scheme.Modules.pullback (f i)).obj M)) ⟶
          (Scheme.Modules.pullback s).obj
            ((Scheme.Modules.pullback a₂).obj ((Scheme.Modules.pullback (f j)).obj M)) :=
      (Scheme.Modules.pullback s).map
        (canonicalTransition (f i) (f j) d a₁ a₂ e₁ e₂ M)
    let C₁ :
        (Scheme.Modules.pullback s).obj
            ((Scheme.Modules.pullback a₁).obj ((Scheme.Modules.pullback (f i)).obj M)) ≅
          (Scheme.Modules.pullback r₁).obj
            ((Scheme.Modules.pullback (p' i)).obj ((Scheme.Modules.pullback (f i)).obj M)) :=
      (Cat.Hom.toNatIso (Mdl.isoMapOfCommSq (CommSq.mk E₁).op.toLoc)).symm.app
        ((Scheme.Modules.pullback (f i)).obj M)
    let C₂ :
        (Scheme.Modules.pullback s).obj
            ((Scheme.Modules.pullback a₂).obj ((Scheme.Modules.pullback (f j)).obj M)) ≅
          (Scheme.Modules.pullback r₂).obj
            ((Scheme.Modules.pullback (p' j)).obj ((Scheme.Modules.pullback (f j)).obj M)) :=
      (Cat.Hom.toNatIso (Mdl.isoMapOfCommSq (CommSq.mk E₂).op.toLoc)).symm.app
        ((Scheme.Modules.pullback (f j)).obj M)
    let K₁ :
        (Scheme.Modules.pullback (p' i)).obj ((Scheme.Modules.pullback (f i)).obj M) ≅
          (Scheme.Modules.pullback (f' i)).obj ((Scheme.Modules.pullback p).obj M) :=
      (Cat.Hom.toNatIso (Mdl.isoMapOfCommSq (CommSq.mk (w i)).op.toLoc)).symm.app M
    let K₂ :
        (Scheme.Modules.pullback (p' j)).obj ((Scheme.Modules.pullback (f j)).obj M) ≅
          (Scheme.Modules.pullback (f' j)).obj ((Scheme.Modules.pullback p).obj M) :=
      (Cat.Hom.toNatIso (Mdl.isoMapOfCommSq (CommSq.mk (w j)).op.toLoc)).symm.app M
    let T₁ :
        (Scheme.Modules.pullback r₁).obj
            ((Scheme.Modules.pullback (f' i)).obj ((Scheme.Modules.pullback p).obj M)) ≅
          (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback p).obj M) :=
      (Cat.Hom.toNatIso (Mdl.mapComp' (f' i).op.toLoc r₁.op.toLoc
        m.op.toLoc (by rw [← G₁]; rfl))).symm.app ((Scheme.Modules.pullback p).obj M)
    let T₂ :
        (Scheme.Modules.pullback r₂).obj
            ((Scheme.Modules.pullback (f' j)).obj ((Scheme.Modules.pullback p).obj M)) ≅
          (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback p).obj M) :=
      (Cat.Hom.toNatIso (Mdl.mapComp' (f' j).op.toLoc r₂.op.toLoc
        m.op.toLoc (by rw [← G₂]; rfl))).symm.app ((Scheme.Modules.pullback p).obj M)
    N ≫ (C₂ ≪≫ (Scheme.Modules.pullback r₂).mapIso K₂ ≪≫ T₂).hom =
      (C₁ ≪≫ (Scheme.Modules.pullback r₁).mapIso K₁ ≪≫ T₁).hom := by
  have h := CategoryTheory.Pseudofunctor.DescentComparison.compareLegs
    Mdl f f' p p' w M d m s i j a₁ a₂ r₁ r₂ e₁ e₂ G₁ G₂ E₁ E₂ hq
  simpa only [
    Cat.Hom.comp_toFunctor, Functor.comp_obj, mdl_map_toFunctor, canonicalTransition] using! h

/-- Canonical overlap coherence in the native module categories.
Every commutative square is supplied by the original geometric maps. -/
theorem canonical_pullback_native_leg_relation
    {ι : Type t} {S S' : Scheme.{u}} {X X' : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) (f' : ∀ i, X' i ⟶ S')
    (p : S' ⟶ S) (p' : ∀ i, X' i ⟶ X i)
    (w : ∀ i, p' i ≫ f i = f' i ≫ p)
    (M : S.Modules)
    {Y V : Scheme.{u}} (d : Y ⟶ S) (m : V ⟶ S') (s : V ⟶ Y)
    (i j : ι) (a₁ : Y ⟶ X i) (a₂ : Y ⟶ X j)
    (r₁ : V ⟶ X' i) (r₂ : V ⟶ X' j)
    (e₁ : a₁ ≫ f i = d) (e₂ : a₂ ≫ f j = d)
    (G₁ : r₁ ≫ f' i = m) (G₂ : r₂ ≫ f' j = m)
    (E₁ : s ≫ a₁ = r₁ ≫ p' i) (E₂ : s ≫ a₂ = r₂ ≫ p' j)
    (hq : s ≫ d = m ≫ p) :
    let N :
        (Scheme.Modules.pullback s).obj
            ((Scheme.Modules.pullback a₁).obj ((Scheme.Modules.pullback (f i)).obj M)) ⟶
          (Scheme.Modules.pullback s).obj
            ((Scheme.Modules.pullback a₂).obj ((Scheme.Modules.pullback (f j)).obj M)) :=
      (Scheme.Modules.pullback s).map
        (canonicalTransition (f i) (f j) d a₁ a₂ e₁ e₂ M)
    let C₁ :
        (Scheme.Modules.pullback s).obj
            ((Scheme.Modules.pullback a₁).obj ((Scheme.Modules.pullback (f i)).obj M)) ≅
          (Scheme.Modules.pullback r₁).obj
            ((Scheme.Modules.pullback (p' i)).obj ((Scheme.Modules.pullback (f i)).obj M)) :=
      (Scheme.Modules.pullbackComp s a₁ ≪≫ Scheme.Modules.pullbackCongr E₁ ≪≫
        (Scheme.Modules.pullbackComp r₁ (p' i)).symm).app
          ((Scheme.Modules.pullback (f i)).obj M)
    let C₂ :
        (Scheme.Modules.pullback s).obj
            ((Scheme.Modules.pullback a₂).obj ((Scheme.Modules.pullback (f j)).obj M)) ≅
          (Scheme.Modules.pullback r₂).obj
            ((Scheme.Modules.pullback (p' j)).obj ((Scheme.Modules.pullback (f j)).obj M)) :=
      (Scheme.Modules.pullbackComp s a₂ ≪≫ Scheme.Modules.pullbackCongr E₂ ≪≫
        (Scheme.Modules.pullbackComp r₂ (p' j)).symm).app
          ((Scheme.Modules.pullback (f j)).obj M)
    let K₁ :
        (Scheme.Modules.pullback (p' i)).obj ((Scheme.Modules.pullback (f i)).obj M) ≅
          (Scheme.Modules.pullback (f' i)).obj ((Scheme.Modules.pullback p).obj M) :=
      (Scheme.Modules.pullbackComp (p' i) (f i) ≪≫ Scheme.Modules.pullbackCongr (w i) ≪≫
        (Scheme.Modules.pullbackComp (f' i) p).symm).app M
    let K₂ :
        (Scheme.Modules.pullback (p' j)).obj ((Scheme.Modules.pullback (f j)).obj M) ≅
          (Scheme.Modules.pullback (f' j)).obj ((Scheme.Modules.pullback p).obj M) :=
      (Scheme.Modules.pullbackComp (p' j) (f j) ≪≫ Scheme.Modules.pullbackCongr (w j) ≪≫
        (Scheme.Modules.pullbackComp (f' j) p).symm).app M
    let T₁ :
        (Scheme.Modules.pullback r₁).obj
            ((Scheme.Modules.pullback (f' i)).obj ((Scheme.Modules.pullback p).obj M)) ≅
          (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback p).obj M) :=
      (Scheme.Modules.pullbackComp r₁ (f' i) ≪≫ Scheme.Modules.pullbackCongr G₁).app
        ((Scheme.Modules.pullback p).obj M)
    let T₂ :
        (Scheme.Modules.pullback r₂).obj
            ((Scheme.Modules.pullback (f' j)).obj ((Scheme.Modules.pullback p).obj M)) ≅
          (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback p).obj M) :=
      (Scheme.Modules.pullbackComp r₂ (f' j) ≪≫ Scheme.Modules.pullbackCongr G₂).app
        ((Scheme.Modules.pullback p).obj M)
    N ≫ (C₂ ≪≫ (Scheme.Modules.pullback r₂).mapIso K₂ ≪≫ T₂).hom =
      (C₁ ≪≫ (Scheme.Modules.pullback r₁).mapIso K₁ ≪≫ T₁).hom := by
  intro N C₁ C₂ K₁ K₂ T₁ T₂
  have H := canonical_pullback_leg_relation
    f f' p p' w M d m s i j a₁ a₂ r₁ r₂ e₁ e₂ G₁ G₂ E₁ E₂ hq
  have hC₁ := square_component_eq s a₁ r₁ (p' i) E₁
    ((Scheme.Modules.pullback (f i)).obj M)
  have hC₂ := square_component_eq s a₂ r₂ (p' j) E₂
    ((Scheme.Modules.pullback (f j)).obj M)
  have hK₁ := square_component_eq (p' i) (f i) (f' i) p (w i) M
  have hK₂ := square_component_eq (p' j) (f j) (f' j) p (w j) M
  have hT₁ := composition_component_eq r₁ (f' i) m G₁ ((Scheme.Modules.pullback p).obj M)
  have hT₂ := composition_component_eq r₂ (f' j) m G₂ ((Scheme.Modules.pullback p).obj M)
  have hmap₁ := congrArg
    (fun e : (Scheme.Modules.pullback (p' i)).obj ((Scheme.Modules.pullback (f i)).obj M) ≅
        (Scheme.Modules.pullback (f' i)).obj ((Scheme.Modules.pullback p).obj M) =>
      (Scheme.Modules.pullback r₁).mapIso e) hK₁
  have hmap₂ := congrArg
    (fun e : (Scheme.Modules.pullback (p' j)).obj ((Scheme.Modules.pullback (f j)).obj M) ≅
        (Scheme.Modules.pullback (f' j)).obj ((Scheme.Modules.pullback p).obj M) =>
      (Scheme.Modules.pullback r₂).mapIso e) hK₂
  have hIso₁ := congrArg₂ Iso.trans hC₁ (congrArg₂ Iso.trans hmap₁ hT₁)
  have hIso₂ := congrArg₂ Iso.trans hC₂ (congrArg₂ Iso.trans hmap₂ hT₂)
  have hleg₁ := congrArg
    (fun e : (Scheme.Modules.pullback s).obj
        ((Scheme.Modules.pullback a₁).obj ((Scheme.Modules.pullback (f i)).obj M)) ≅
        (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback p).obj M) => e.hom) hIso₁
  have hleg₂ := congrArg
    (fun e : (Scheme.Modules.pullback s).obj
        ((Scheme.Modules.pullback a₂).obj ((Scheme.Modules.pullback (f j)).obj M)) ≅
        (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback p).obj M) => e.hom) hIso₂
  have hsecond := congrArg
    (fun z : (Scheme.Modules.pullback s).obj
        ((Scheme.Modules.pullback a₂).obj ((Scheme.Modules.pullback (f j)).obj M)) ⟶
        (Scheme.Modules.pullback m).obj ((Scheme.Modules.pullback p).obj M) => N ≫ z) hleg₂
  exact hsecond.symm.trans (H.trans hleg₁)

end AlgebraicCurves.Geometry.Sheaves.DescentComparison
