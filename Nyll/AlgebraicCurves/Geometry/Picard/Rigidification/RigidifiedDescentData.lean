/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Descent.InvertibleIsoToDescentDataIsAffineHom
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleIsoMapPullbackRigSectionCompEq
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleIsoEqMapPullbackRigSectionCompEq
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackCompPullbackCongrPasteSquaresApp

public import Nyll.SchemeTheory.Modules.Functoriality.CanonicalPullbackLegRelation

/-! # Descent of a rigidified family

Trivializations along the section determine the transition isomorphisms
uniquely. The compatibility of a transition with these trivializations
persists under any refinement. Applying this to the diagonal and to the
three projections from the triple intersection gives a descent datum.
-/

@[expose] public section

noncomputable section

universe u w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open NeronModelInfra AlgebraicCurves.Geometry.Sheaves.DescentComparison

namespace AlgebraicGeometry.RelPicard.RigidifiedDescent

namespace ModuleDescent

/-- The pseudofunctor of modules used for descent. -/
abbrev MOD := Scheme.Modules.pseudofunctor.{u}.comp Bicategory.Adj.forget₁

end ModuleDescent

open ModuleDescent

/-- Compare iterated pullback with pullback along the given composite. -/
abbrev τ {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (d : X ⟶ Z) (h : a ≫ b = d) :=
  Scheme.Modules.pullbackComp a b ≪≫ Scheme.Modules.pullbackCongr h

/-- Pullback comparison for a commutative square. -/
abbrev sqIso {X Y Z W : Scheme.{u}} {a : X ⟶ Y} {b : Y ⟶ W} {p : X ⟶ Z} {q : Z ⟶ W}
    (h : a ≫ b = p ≫ q) :=
  Scheme.Modules.pullbackComp a b ≪≫ Scheme.Modules.pullbackCongr h ≪≫
    (Scheme.Modules.pullbackComp p q).symm

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
  (ε : SchemeHomOver (𝟙 (Spec (.of R))) c)

section

variable {T X Y : Scheme.{u}} {t : T ⟶ Spec (.of R)} {x : X ⟶ Spec (.of R)}
  {y : Y ⟶ Spec (.of R)} (a : SchemeHomOver x t) (b : SchemeHomOver y t)

theorem isPullback_baseChangeSnd_snd :
    IsPullback (baseChangeSnd c a) (pullback.snd c x) (pullback.snd c t) a.val :=
  RelPicard.isPullback_baseChangeSnd c a

theorem isPullback_baseChangeSnd {Z : Scheme.{u}} {z : Z ⟶ Spec (.of R)}
    (p : SchemeHomOver z x) (q : SchemeHomOver z y) (h : IsPullback p.val q.val a.val b.val) :
    IsPullback (baseChangeSnd c p) (baseChangeSnd c q) (baseChangeSnd c a) (baseChangeSnd c b) :=
  RelPicard.isPullback_baseChangeSnd_of_isPullback c a b p q h

/-- The structure morphism of the overlap. -/
abbrev strMap₁₂ := pullback.fst a.val b.val ≫ x

/-- First projection of the overlap. -/
abbrev pr₁ : SchemeHomOver (strMap₁₂ a b) x := ⟨pullback.fst a.val b.val, rfl⟩

/-- Second projection of the overlap. -/
abbrev pr₂ : SchemeHomOver (strMap₁₂ a b) y :=
  ⟨pullback.snd a.val b.val, by
    exact (congrArg (pullback.snd a.val b.val ≫ ·) b.property.symm).trans
      ((show pullback.fst a.val b.val ≫ a.val ≫ t = pullback.snd a.val b.val ≫ b.val ≫ t by
          rw [pullback.condition_assoc]).symm.trans
        (congrArg (pullback.fst a.val b.val ≫ ·) a.property))⟩

/-- Chosen pullback for two base changes. -/
abbrev pair : ChosenPullback (baseChangeSnd c a) (baseChangeSnd c b) :=
  let square := isPullback_baseChangeSnd c a b (pr₁ a b) (pr₂ a b)
    (IsPullback.of_hasPullback a.val b.val)
  { pullback := pullback c (strMap₁₂ a b)
    p₁ := baseChangeSnd c (pr₁ a b)
    p₂ := baseChangeSnd c (pr₂ a b)
    condition := square.w
    isLimit := square.isLimit
    p := baseChangeSnd c (postComp a (pr₁ a b))
    hp₁ := baseChangeSnd_comp c _ _ }

end

section
variable {Z : Scheme.{u}} (z : Z ⟶ Spec (.of R))
theorem hom_eq_of_map_rigSection_eq
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let : Algebra A
          Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
        Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A
          Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)))
    {L₁ L₂ : (Limits.pullback c z).Modules}
    (h₁ : Scheme.Modules.IsInvertible L₁) (h₂ : Scheme.Modules.IsInvertible L₂)
    (r₂ : Nonempty ((Scheme.Modules.pullback (rigSection c z ε)).obj L₂
        ≅ SheafOfModules.unit Z.ringCatSheaf))
    (φ ψ : L₁ ⟶ L₂) (hφ : IsIso φ) (hψ : IsIso ψ)
    (h : (Scheme.Modules.pullback (rigSection c z ε)).map φ
        = (Scheme.Modules.pullback (rigSection c z ε)).map ψ) :
    φ = ψ := by
  let α := (Scheme.Modules.pullback (rigSection c z ε)).mapIso (asIso φ) ≪≫ r₂.some
  let P : RigidifiedLineBundle c ε z := ⟨L₁, h₁, ⟨α⟩⟩
  let Q : RigidifiedLineBundle c ε z := ⟨L₂, h₂, r₂⟩
  suffices asIso φ = asIso ψ from congrArg Iso.hom this
  apply RigidifiedLineBundle.rigSection_mapIso_comp_injective R c ε hH0 z P Q α r₂.some
  exact Iso.ext (congrArg (· ≫ r₂.some.hom) h)

theorem exists_iso_map_rigSection_eq {L₁ L₂ : (Limits.pullback c z).Modules}
    (h₁ : Scheme.Modules.IsInvertible L₁) (h₂ : Scheme.Modules.IsInvertible L₂) {W : Z.Modules}
    (θ₁ : (Scheme.Modules.pullback (rigSection c z ε)).obj L₁ ≅ W)
    (θ₂ : (Scheme.Modules.pullback (rigSection c z ε)).obj L₂ ≅ W)
    (ω : W ≅ SheafOfModules.unit Z.ringCatSheaf) (e : Nonempty (L₁ ≅ L₂)) :
    ∃ Φ : L₁ ≅ L₂, (Scheme.Modules.pullback (rigSection c z ε)).map Φ.hom = θ₁.hom ≫ θ₂.inv := by
  let A : RigidifiedLineBundle c ε z := ⟨_, h₁, ⟨θ₁ ≪≫ ω⟩⟩
  let B : RigidifiedLineBundle c ε z := ⟨_, h₂, ⟨θ₂ ≪≫ ω⟩⟩
  obtain ⟨d, hd⟩ := RigidifiedLineBundle.exists_iso_map_pullback_rigSection_comp_eq
    R c ε z A B (θ₁ ≪≫ ω) (θ₂ ≪≫ ω) e.some
  refine ⟨d, (Iso.eq_comp_inv θ₂).mpr ?_⟩
  apply (Iso.cancel_iso_hom_right _ _ ω).mp
  erw [Category.assoc]
  exact congrArg Iso.hom hd

end

section Datum
variable {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
  {ι : Type w} {U : ι → Scheme.{u}} {u : ∀ i, U i ⟶ Spec (CommRingCat.of R)}
  (f : ∀ i, SchemeHomOver (u i) t) (M : ∀ i, RigidifiedLineBundle c ε (u i))
  (hM : ∀ (i j : ι) (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R))
    (p₁ : SchemeHomOver z (u i)) (p₂ : SchemeHomOver z (u j)),
    p₁.val ≫ (f i).val = p₂.val ≫ (f j).val →
        Nonempty (((M i).pullbackAlong p₁).L ≅ ((M j).pullbackAlong p₂).L))

/-- The covering family on the curve. -/
abbrev fF (i : ι) := baseChangeSnd c (f i)
/-- Chosen pullback over a pair of charts. -/
abbrev sqF (i j : ι) := pair c (f i) (f j)
/-- The overlap map to the test scheme. -/
abbrev wT (i j : ι) := pullback.fst (f i).val (f j).val ≫ (f i).val

theorem pr₂_comp_eq_wT (i j : ι) : (pr₂ (f i) (f j)).val ≫ (f j).val = wT f i j :=
  pullback.condition.symm

section Triple

variable (i j k : ι)

/-- Projection onto the first pair. -/
abbrev pair12 := pr₁ (pr₂ (f i) (f j)) (pr₁ (f j) (f k))
/-- Projection onto the last pair. -/
abbrev pair23 := pr₂ (pr₂ (f i) (f j)) (pr₁ (f j) (f k))
/-- First map from the triple overlap. -/
abbrev chartOne := postComp (pr₁ (f i) (f j)) (pair12 f i j k)
/-- Middle map from the triple overlap. -/
abbrev chartTwo := postComp (pr₂ (f i) (f j)) (pair12 f i j k)
/-- Last map from the triple overlap. -/
abbrev chartThree := postComp (pr₂ (f j) (f k)) (pair23 f i j k)

theorem midEq : (pair23 f i j k).val ≫ (pr₁ (f j) (f k)).val = (chartTwo f i j k).val :=
  pullback.condition.symm

theorem firstEq :
    (chartOne f i j k).val ≫ (f i).val = (chartTwo f i j k).val ≫ (f j).val := by
  change ((pair12 f i j k).val ≫ (pr₁ (f i) (f j)).val) ≫ _ =
    ((pair12 f i j k).val ≫ (pr₂ (f i) (f j)).val) ≫ _
  rw [Category.assoc, Category.assoc, pr₂_comp_eq_wT]

theorem lastEq :
    (chartThree f i j k).val ≫ (f k).val = (chartTwo f i j k).val ≫ (f j).val := by
  change ((pair23 f i j k).val ≫ (pr₂ (f j) (f k)).val) ≫ _ = _
  rw [Category.assoc, pr₂_comp_eq_wT, ← midEq, Category.assoc]

/-- Projection onto the outer pair. -/
def pair13 : SchemeHomOver
    (strMap₁₂ (pr₂ (f i) (f j)) (pr₁ (f j) (f k))) (strMap₁₂ (f i) (f k)) :=
  ⟨pullback.lift (chartOne f i j k).val (chartThree f i j k).val
    ((firstEq f i j k).trans (lastEq f i j k).symm), by
      unfold strMap₁₂
      rw [pullback.lift_fst_assoc]
      exact (chartOne f i j k).property⟩

/-- Chosen pullback over three charts. -/
abbrev sq₃F : ChosenPullback₃ (sqF c f i j) (sqF c f j k) (sqF c f i k) where
  chosenPullback := pair c (pr₂ (f i) (f j)) (pr₁ (f j) (f k))
  p₁ := baseChangeSnd c (chartOne f i j k)
  p₃ := baseChangeSnd c (chartThree f i j k)
  p := baseChangeSnd c (postComp (postComp (f i) (pr₁ (f i) (f j))) (pair12 f i j k))
  hp₁ := baseChangeSnd_comp c (pr₁ (f i) (f j)) (pair12 f i j k)
  hp₃ := baseChangeSnd_comp c (pr₂ (f j) (f k)) (pair23 f i j k)
  l :=
    { f := baseChangeSnd c (pair13 f i j k)
      f_p₁ := (baseChangeSnd_comp c (pr₁ (f i) (f k)) (pair13 f i j k)).trans
        (congrArg (baseChangeSnd c) (Subtype.ext (pullback.lift_fst _ _ _)))
      f_p₂ := (baseChangeSnd_comp c (pr₂ (f i) (f k)) (pair13 f i j k)).trans
        (congrArg (baseChangeSnd c) (Subtype.ext (pullback.lift_snd _ _ _)))
      f_p := by
        refine (baseChangeSnd_comp c (postComp (f i) (pr₁ (f i) (f k)))
          (pair13 f i j k)).trans (congrArg (baseChangeSnd c) (Subtype.ext ?_))
        change (pair13 f i j k).val ≫ pullback.fst _ _ ≫ (f i).val =
          (pair12 f i j k).val ≫ pullback.fst _ _ ≫ (f i).val
        rw [← Category.assoc, ← Category.assoc, show (pair13 f i j k).val ≫
          pullback.fst (f i).val (f k).val = (chartOne f i j k).val from pullback.lift_fst _ _ _]
        rfl }

end Triple

/-- The chosen rigidification on a chart. -/
def baseFrame (i : ι) :=
  (M i).rigidified.some ≪≫ (Scheme.Modules.pullbackUnitIso (f i).val).symm

/-- Restrict a chart rigidification to a test scheme. -/
def frame (i : ι) {Z : Scheme.{u}} {z : Z ⟶ Spec (.of R)}
    (g : pullback c z ⟶ pullback c (u i)) (r : Z ⟶ U i)
    (H : rigSection c z ε ≫ g = r ≫ rigSection c (u i) ε) (d : Z ⟶ T)
    (hr : r ≫ (f i).val = d) :=
  (sqIso H).app (M i).L ≪≫ (Scheme.Modules.pullback r).mapIso (baseFrame c ε f M i) ≪≫
    (τ r (f i).val d hr).app T.unitModule

/-- The induced frame over a common refinement. -/
abbrev pairFrame (i : ι) {V : Scheme.{u}} {v : V ⟶ Spec (.of R)}
    (p : SchemeHomOver v (u i)) (m : V ⟶ T) (hp : p.val ≫ (f i).val = m) :=
  frame c ε f M i (baseChangeSnd c p) p.val (rigSection_baseChangeSnd c ε p) m hp

open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_pullbackComp_pullbackCongr_pasteSquares_app.AlgebraicGeometry.Scheme.Modules
  (τ_paste_app) in
private theorem refineFrame (i : ι) {V Z : Scheme.{u}} {v : V ⟶ Spec (.of R)}
    {z : Z ⟶ Spec (.of R)} (p : SchemeHomOver v (u i)) (m : V ⟶ T)
    (hp : p.val ≫ (f i).val = m) (a : SchemeHomOver z v)
    (g : pullback c z ⟶ pullback c (u i)) (hg : baseChangeSnd c a ≫ baseChangeSnd c p = g)
    (r : Z ⟶ U i) (ha : a.val ≫ p.val = r) (H : rigSection c z ε ≫ g = r ≫ rigSection c (u i) ε)
    (d : Z ⟶ T) (hr : r ≫ (f i).val = d) (hd : a.val ≫ m = d) :
    (Scheme.Modules.pullback (rigSection c z ε)).map
      ((τ _ _ g hg).hom.app (M i).L) ≫ (frame c ε f M i g r H d hr).hom =
    (sqIso (rigSection_baseChangeSnd c ε a)).hom.app
        ((Scheme.Modules.pullback (baseChangeSnd c p)).obj (M i).L) ≫
      (Scheme.Modules.pullback a.val).map (pairFrame c ε f M i p m hp).hom ≫
        (τ _ _ _ hd).hom.app T.unitModule := by
  have paste := Scheme.Modules.pullbackComp_pullbackCongr_pasteSquares_app
    _ _ g hg _ _ _ _ _ _ ha (rigSection_baseChangeSnd c ε a)
    (rigSection_baseChangeSnd c ε p) H (M i).L
  have nat := (τ _ _ _ ha).hom.naturality (baseFrame c ε f M i).hom
  have assoc := τ_paste_app
    a.val p.val (f i).val r m d ha hp hr T.unitModule
  change (τ _ _ _ ha).hom.app _ ≫ (τ _ _ _ hr).hom.app _ =
    (Scheme.Modules.pullback a.val).map ((τ _ _ _ hp).hom.app _) ≫ (τ _ _ _ hd).hom.app _ at assoc
  simp only [Functor.comp_map] at nat
  unfold pairFrame frame
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at paste ⊢
  rw [← Category.assoc, ← paste]
  simp only [Category.assoc, CategoryTheory.Functor.map_comp]
  simp only [Iso.trans_hom] at nat assoc
  rw [← reassoc_of% nat, assoc]

/-- The frame from the first chart. -/
abbrev startFrame (i j : ι) :=
  pairFrame c ε f M i (pr₁ (f i) (f j)) (wT f i j) rfl

/-- The frame from the second chart. -/
abbrev endFrame (i j : ι) :=
  pairFrame c ε f M j (pr₂ (f i) (f j)) (wT f i j) (pr₂_comp_eq_wT f i j)

include hM in
/-- Choose an overlap isomorphism preserving the frames. -/
theorem normalize (i j : ι) :
    ∃ e : (Scheme.Modules.pullback (sqF c f i j).p₁).obj (M i).L ≅
        (Scheme.Modules.pullback (sqF c f i j).p₂).obj (M j).L,
      (Scheme.Modules.pullback (rigSection c (strMap₁₂ (f i) (f j)) ε)).map e.hom ≫
        (endFrame c ε f M i j).hom = (startFrame c ε f M i j).hom := by
  obtain ⟨e, he⟩ := exists_iso_map_rigSection_eq c ε _ ((M i).isInvertible.pullback _)
    ((M j).isInvertible.pullback _) (startFrame c ε f M i j) (endFrame c ε f M i j)
    (Scheme.Modules.pullbackUnitIso (wT f i j))
    (hM i j _ _ (pr₁ (f i) (f j)) (pr₂ (f i) (f j)) pullback.condition)
  exact ⟨e, (Iso.eq_comp_inv _).mp he⟩

/-- The normalized transition isomorphism. -/
abbrev arrow (i j : ι) := (normalize c ε f M hM i j).choose

/-- Restrict an isomorphism along a map into the overlap. -/
def restrictIso {X Y V Z : Scheme.{u}} {P : X.Modules} {Q : Y.Modules}
    {p : V ⟶ X} {q : V ⟶ Y}
    (e : (Scheme.Modules.pullback p).obj P ≅ (Scheme.Modules.pullback q).obj Q)
    (a : Z ⟶ V) (g : Z ⟶ X) (h : Z ⟶ Y) (hg : a ≫ p = g) (hh : a ≫ q = h) :=
  ((τ a p g hg).app P).symm ≪≫ (Scheme.Modules.pullback a).mapIso e ≪≫ (τ a q h hh).app Q

theorem restrictHom {X Y V Z : Scheme.{u}} {P : X.Modules} {Q : Y.Modules}
    {p : V ⟶ X} {q : V ⟶ Y}
    (e : (Scheme.Modules.pullback p).obj P ≅ (Scheme.Modules.pullback q).obj Q)
    (a : Z ⟶ V) (g : Z ⟶ X) (h : Z ⟶ Y) (hg : a ≫ p = g) (hh : a ≫ q = h) :
    LocallyDiscreteOpToCat.pullHom (F := MOD) (M₁ := P) (M₂ := Q)
      e.hom a g h hg hh = (restrictIso e a g h hg hh).hom := by
  exact congrArg₂ (fun l r => l ≫ (Scheme.Modules.pullback a).map e.hom ≫ r)
    (congrArg Iso.inv (composition_component_eq a p g hg P))
    (congrArg Iso.hom (composition_component_eq a q h hh Q))

private theorem transportFrame {A B C D : Type*}
    [Category A] [Category B] [Category C] [Category D]
    (F : A ⥤ B) (G : C ⥤ D) (P : A ⥤ C) (Q : B ⥤ D)
    (η : F ⋙ Q ⟶ P ⋙ G) {X Y : A} {U V : B} {W : C} {Z : D}
    (e : X ≅ Y) (l : F.obj X ≅ U) (r : F.obj Y ≅ V)
    (x : P.obj X ⟶ W) (y : P.obj Y ⟶ W) (z : G.obj W ⟶ Z)
    (a : Q.obj U ⟶ Z) (b : Q.obj V ⟶ Z)
    (hx : Q.map l.hom ≫ a = η.app X ≫ G.map x ≫ z)
    (hy : Q.map r.hom ≫ b = η.app Y ≫ G.map y ≫ z)
    (he : P.map e.hom ≫ y = x) :
    Q.map (l.symm ≪≫ F.mapIso e ≪≫ r).hom ≫ b = a := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc, hy]
  apply (Iso.inv_comp_eq (Q.mapIso l)).mpr
  have nat := η.naturality e.hom
  simp only [Functor.comp_map] at nat
  rw [Functor.mapIso_hom, hx, reassoc_of% nat, ← Category.assoc (G.map _),
    ← G.map_comp, he]

private theorem refineArrow (i j : ι) {Z : Scheme.{u}} {z : Z ⟶ Spec (.of R)}
    (a : SchemeHomOver z (strMap₁₂ (f i) (f j)))
    (g : pullback c z ⟶ pullback c (u i)) (h : pullback c z ⟶ pullback c (u j))
    (hg : baseChangeSnd c a ≫ (sqF c f i j).p₁ = g)
    (hh : baseChangeSnd c a ≫ (sqF c f i j).p₂ = h)
    (r : Z ⟶ U i) (s : Z ⟶ U j)
    (hr : a.val ≫ (pr₁ (f i) (f j)).val = r) (hs : a.val ≫ (pr₂ (f i) (f j)).val = s)
    (H : rigSection c z ε ≫ g = r ≫ rigSection c (u i) ε)
    (K : rigSection c z ε ≫ h = s ≫ rigSection c (u j) ε)
    (d : Z ⟶ T) (dr : r ≫ (f i).val = d) (ds : s ≫ (f j).val = d) :
    (Scheme.Modules.pullback (rigSection c z ε)).map
      (restrictIso (arrow c ε f M hM i j) (baseChangeSnd c a) g h hg hh).hom ≫
      (frame c ε f M j h s K d ds).hom = (frame c ε f M i g r H d dr).hom := by
  have hd : a.val ≫ wT f i j = d := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (f i).val) hr).trans dr)
  have src := refineFrame c ε f M i (pr₁ (f i) (f j)) _ rfl a g hg r hr H d dr hd
  have tgt := refineFrame c ε f M j (pr₂ (f i) (f j)) _ (pr₂_comp_eq_wT f i j)
    a h hh s hs K d ds hd
  exact transportFrame (Scheme.Modules.pullback (baseChangeSnd c a))
    (Scheme.Modules.pullback a.val)
    (Scheme.Modules.pullback (rigSection c (strMap₁₂ (f i) (f j)) ε))
    (Scheme.Modules.pullback (rigSection c z ε))
    (sqIso (rigSection_baseChangeSnd c ε a)).hom (arrow c ε f M hM i j)
    ((τ _ _ _ hg).app (M i).L) ((τ _ _ _ hh).app (M j).L)
    (startFrame c ε f M i j).hom (endFrame c ε f M i j).hom
    ((τ _ _ _ hd).hom.app T.unitModule) _ _ src tgt (normalize c ε f M hM i j).choose_spec

/-- Global functions on every affine base change come from the base. -/
abbrev sectionsBijective :=
  ∀ (A : Type u) [CommRing A] [Algebra R A],
    let : Algebra A Γ(pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
      Scheme.TwoAffineOpenCover.algebraOfHom
        (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
    Function.Bijective (algebraMap A Γ(pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤))

variable (hH0 : sectionsBijective c)

/-- The diagonal of a chart over the base. -/
def diagonal (i : ι) : SchemeHomOver (u i) (strMap₁₂ (f i) (f i)) :=
  ⟨pullback.lift (𝟙 _) (𝟙 _) rfl, (pullback.lift_fst_assoc _ _ _ _).trans (Category.id_comp _)⟩

include hH0 in
theorem selfLaw (i : ι)
    (p : baseChangeSnd c (diagonal f i) ≫ (sqF c f i i).p₁ = 𝟙 _)
    (q : baseChangeSnd c (diagonal f i) ≫ (sqF c f i i).p₂ = 𝟙 _) :
    (restrictIso (arrow c ε f M hM i i) (baseChangeSnd c (diagonal f i))
      (𝟙 _) (𝟙 _) p q).hom = 𝟙 _ := by
  have H : rigSection c (u i) ε ≫ 𝟙 _ = 𝟙 _ ≫ rigSection c (u i) ε := by
    rw [Category.comp_id, Category.id_comp]
  let F := frame c ε f M i (𝟙 _) (𝟙 _) H (f i).val (Category.id_comp _)
  have E := refineArrow c ε f M hM i i (diagonal f i) _ _ p q (𝟙 _) (𝟙 _)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) H H (f i).val
    (Category.id_comp _) (Category.id_comp _)
  refine hom_eq_of_map_rigSection_eq c ε _ hH0 ((M i).isInvertible.pullback _)
    ((M i).isInvertible.pullback _) ⟨F ≪≫ Scheme.Modules.pullbackUnitIso _⟩ _ _
    (by infer_instance) (by infer_instance) ?_
  apply (cancel_mono F.hom).mp
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact E

private theorem compareFrames {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {X Y Z : C} {T : D} (l : X ⟶ Y) (r : Y ⟶ Z) (s : X ⟶ Z)
    (x : F.obj X ⟶ T) (y : F.obj Y ⟶ T) (z : F.obj Z ≅ T)
    (A : F.map l ≫ y = x) (B : F.map r ≫ z.hom = y) (E : F.map s ≫ z.hom = x) :
    F.map (l ≫ r) = F.map s := by
  apply (cancel_mono z.hom).mp
  rw [CategoryTheory.Functor.map_comp, Category.assoc, B, A, E]

/-- The transition maps compose after restriction along the three legs of a cone. -/
def Triangle {X Y Z U V W A : Scheme.{u}}
    {P : X.Modules} {Q : Y.Modules} {R : Z.Modules}
    {p : U ⟶ X} {q : U ⟶ Y} {r : V ⟶ Y} {s : V ⟶ Z} {t : W ⟶ X} {u : W ⟶ Z}
    (e : (Scheme.Modules.pullback p).obj P ≅ (Scheme.Modules.pullback q).obj Q)
    (f : (Scheme.Modules.pullback r).obj Q ≅ (Scheme.Modules.pullback s).obj R)
    (g : (Scheme.Modules.pullback t).obj P ≅ (Scheme.Modules.pullback u).obj R)
    (a : A ⟶ X) (b : A ⟶ Y) (c : A ⟶ Z)
    (l : A ⟶ U) (m : A ⟶ V) (n : A ⟶ W)
    (h₁ : l ≫ p = a) (h₂ : l ≫ q = b) (h₃ : m ≫ r = b)
    (h₄ : m ≫ s = c) (h₅ : n ≫ t = a) (h₆ : n ≫ u = c) : Prop :=
  (restrictIso e l a b h₁ h₂).hom ≫ (restrictIso f m b c h₃ h₄).hom =
    (restrictIso g n a c h₅ h₆).hom

/-- The cocycle equation for an isomorphism on each chosen overlap. -/
def Cocycle {S : Scheme.{u}} {I : Type w} {X : I → Scheme.{u}}
    {g : ∀ i, X i ⟶ S} (sq : ∀ i j, ChosenPullback (g i) (g j))
    (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))
    (L : ∀ i, (X i).Modules)
    (e : ∀ i j, (Scheme.Modules.pullback (sq i j).p₁).obj (L i) ≅
      (Scheme.Modules.pullback (sq i j).p₂).obj (L j))
    : Prop :=
  ∀ i j k, let D := sq₃ i j k
    Triangle (e i j) (e j k) (e i k) D.p₁ D.p₂ D.p₃ D.p₁₂ D.p₂₃ D.p₁₃
      D.p₁₂_p₁ D.p₁₂_p₂ D.p₂₃_p₂ D.p₂₃_p₃ D.p₁₃_p₁ D.p₁₃_p₃

include hH0 in
private theorem compatible {V : Scheme.{u}} {v : V ⟶ Spec (.of R)}
    {A B C : (pullback c v).Modules} (l : A ≅ B) (r : B ≅ C) (s : A ≅ C)
    (hA : Scheme.Modules.IsInvertible A) (hC : Scheme.Modules.IsInvertible C)
    (d : V ⟶ T)
    (x : (Scheme.Modules.pullback (rigSection c v ε)).obj A ≅
      (Scheme.Modules.pullback d).obj T.unitModule)
    (y : (Scheme.Modules.pullback (rigSection c v ε)).obj B ≅
      (Scheme.Modules.pullback d).obj T.unitModule)
    (z : (Scheme.Modules.pullback (rigSection c v ε)).obj C ≅
      (Scheme.Modules.pullback d).obj T.unitModule)
    (hl : (Scheme.Modules.pullback (rigSection c v ε)).map l.hom ≫ y.hom = x.hom)
    (hr : (Scheme.Modules.pullback (rigSection c v ε)).map r.hom ≫ z.hom = y.hom)
    (hs : (Scheme.Modules.pullback (rigSection c v ε)).map s.hom ≫ z.hom = x.hom) :
    l.hom ≫ r.hom = s.hom :=
  hom_eq_of_map_rigSection_eq c ε v hH0 hA hC ⟨z ≪≫ Scheme.Modules.pullbackUnitIso d⟩
    _ _ (by infer_instance) (by infer_instance) (compareFrames _ _ _ _ _ _ z hl hr hs)

include hH0 in
private theorem testTriple (i j k : ι) {V : Scheme.{u}} {v : V ⟶ Spec (.of R)}
    (x : SchemeHomOver v (u i)) (y : SchemeHomOver v (u j)) (z : SchemeHomOver v (u k))
    (l : SchemeHomOver v (strMap₁₂ (f i) (f j)))
    (r : SchemeHomOver v (strMap₁₂ (f j) (f k)))
    (s : SchemeHomOver v (strMap₁₂ (f i) (f k)))
    (lx : l.val ≫ (pr₁ (f i) (f j)).val = x.val)
    (ly : l.val ≫ (pr₂ (f i) (f j)).val = y.val)
    (ry : r.val ≫ (pr₁ (f j) (f k)).val = y.val)
    (rz : r.val ≫ (pr₂ (f j) (f k)).val = z.val)
    (sx : s.val ≫ (pr₁ (f i) (f k)).val = x.val)
    (sz : s.val ≫ (pr₂ (f i) (f k)).val = z.val)
    (dx : x.val ≫ (f i).val = y.val ≫ (f j).val)
    (dz : z.val ≫ (f k).val = y.val ≫ (f j).val)
    (hlx : baseChangeSnd c l ≫ (sqF c f i j).p₁ = baseChangeSnd c x)
    (hly : baseChangeSnd c l ≫ (sqF c f i j).p₂ = baseChangeSnd c y)
    (hry : baseChangeSnd c r ≫ (sqF c f j k).p₁ = baseChangeSnd c y)
    (hrz : baseChangeSnd c r ≫ (sqF c f j k).p₂ = baseChangeSnd c z)
    (hsx : baseChangeSnd c s ≫ (sqF c f i k).p₁ = baseChangeSnd c x)
    (hsz : baseChangeSnd c s ≫ (sqF c f i k).p₂ = baseChangeSnd c z) :
    Triangle (arrow c ε f M hM i j) (arrow c ε f M hM j k) (arrow c ε f M hM i k)
      (baseChangeSnd c x) (baseChangeSnd c y) (baseChangeSnd c z)
      (baseChangeSnd c l) (baseChangeSnd c r) (baseChangeSnd c s)
      hlx hly hry hrz hsx hsz := by
  unfold Triangle
  let d := y.val ≫ (f j).val
  have X := rigSection_baseChangeSnd c ε x
  have Y := rigSection_baseChangeSnd c ε y
  have Z := rigSection_baseChangeSnd c ε z
  exact compatible c ε hH0
    (restrictIso (p := (sqF c f i j).p₁) (q := (sqF c f i j).p₂)
        (P := (M i).L) (Q := (M j).L) (arrow c ε f M hM i j) (baseChangeSnd c l) _ _ hlx hly)
    (restrictIso (p := (sqF c f j k).p₁) (q := (sqF c f j k).p₂)
        (P := (M j).L) (Q := (M k).L) (arrow c ε f M hM j k) (baseChangeSnd c r) _ _ hry hrz)
    (restrictIso (p := (sqF c f i k).p₁) (q := (sqF c f i k).p₂)
        (P := (M i).L) (Q := (M k).L) (arrow c ε f M hM i k) (baseChangeSnd c s) _ _ hsx hsz)
    ((M i).isInvertible.pullback _) ((M k).isInvertible.pullback _) d
    (frame c ε f M i _ x.val X d dx)
    (frame c ε f M j _ y.val Y d rfl)
    (frame c ε f M k _ z.val Z d dz)
    (refineArrow c ε f M hM i j l _ _ hlx hly _ _ lx ly X Y d dx rfl)
    (refineArrow c ε f M hM j k r _ _ hry hrz _ _ ry rz Y Z d rfl dz)
    (refineArrow c ε f M hM i k s _ _ hsx hsz _ _ sx sz X Z d dx dz)

include hH0 in
theorem tripleLaw :
    Cocycle (sqF c f) (sq₃F c f) (fun i => (M i).L) (arrow c ε f M hM) := by
  intro i j k D
  have H := testTriple c ε f M hM hH0 i j k
    (v := strMap₁₂ (pr₂ (f i) (f j)) (pr₁ (f j) (f k)))
    (chartOne f i j k) (chartTwo f i j k) (chartThree f i j k)
    (pair12 f i j k) (pair23 f i j k) (pair13 f i j k)
    rfl rfl (midEq f i j k) rfl (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (firstEq f i j k) (lastEq f i j k)
    D.p₁₂_p₁ D.p₁₂_p₂ D.p₂₃_p₂ D.p₂₃_p₃ D.p₁₃_p₁ D.p₁₃_p₃
  exact H

/-- Assemble the chosen overlap isomorphisms using their diagonal and triple laws. -/
def assemble {S : Scheme.{u}} {I : Type w} {X : I → Scheme.{u}}
    {g : ∀ i, X i ⟶ S} (sq : ∀ i j, ChosenPullback (g i) (g j))
    (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))
    (L : ∀ i, (X i).Modules)
    (e : ∀ i j, (Scheme.Modules.pullback (sq i j).p₁).obj (L i) ≅
      (Scheme.Modules.pullback (sq i j).p₂).obj (L j))
    (diag : ∀ i, ∃ (a : X i ⟶ (sq i i).pullback)
      (P : a ≫ (sq i i).p₁ = 𝟙 _) (Q : a ≫ (sq i i).p₂ = 𝟙 _),
      (restrictIso (e i i) a _ _ P Q).hom = 𝟙 _)
    (comp : Cocycle sq sq₃ L e) :
    MOD.DescentData g := by
  unfold Cocycle Triangle at comp
  apply (DescentData'.toDescentDataFunctor MOD sq sq₃).obj
  refine { obj := L, hom := fun i j => (e i j).hom,
           pullHom'_hom_self := ?_, pullHom'_hom_comp := ?_ }
  · intro i
    obtain ⟨a, P, Q, eq⟩ := diag i
    exact (DescentData'.pullHom'_eq_pullHom (F := MOD) (sq := sq)
      (obj := L) (obj' := L) (fun i j => (e i j).hom) (g i) (𝟙 _) (𝟙 _) a
      (Category.id_comp _) (Category.id_comp _) P Q).trans
        ((restrictHom (e i i) a _ _ P Q).trans eq)
  · intro i j k
    let D := sq₃ i j k
    rw [DescentData'.pullHom'₁₂_eq_pullHom_of_chosenPullback₃ (sq₃ := sq₃)
        (F := MOD) (obj := L) (obj' := L) (hom := fun i j => (e i j).hom) i j k,
      DescentData'.pullHom'₂₃_eq_pullHom_of_chosenPullback₃ (sq₃ := sq₃)
        (F := MOD) (obj := L) (obj' := L) (hom := fun i j => (e i j).hom) i j k,
      DescentData'.pullHom'₁₃_eq_pullHom_of_chosenPullback₃ (sq₃ := sq₃)
        (F := MOD) (obj := L) (obj' := L) (hom := fun i j => (e i j).hom) i j k]
    refine Eq.trans ?_ ((comp i j k).trans
      (restrictHom (e i k) D.p₁₃ D.p₁ D.p₃ D.p₁₃_p₁ D.p₁₃_p₃).symm)
    exact congrArg₂ (fun a b => a ≫ b)
      (restrictHom (e i j) D.p₁₂ D.p₁ D.p₂ D.p₁₂_p₁ D.p₁₂_p₂)
      (restrictHom (e j k) D.p₂₃ D.p₂ D.p₃ D.p₂₃_p₂ D.p₂₃_p₃)

/-- Descent datum of the rigidified family. -/
def familyDatum : MOD.DescentData (fF c f) := by
  refine assemble (sqF c f) (sq₃F c f) (fun i => (M i).L) (arrow c ε f M hM)
    ?_ (tripleLaw c ε f M hM hH0)
  · intro i
    let a := diagonal f i
    have diag (p : SchemeHomOver (strMap₁₂ (f i) (f i)) (u i)) (e : a.val ≫ p.val = 𝟙 _) :
        baseChangeSnd c a ≫ baseChangeSnd c p = 𝟙 _ :=
      (baseChangeSnd_comp c p a).trans
        ((congrArg (baseChangeSnd c) (show postComp p a =
          (⟨𝟙 _, Category.id_comp _⟩ : SchemeHomOver (u i) (u i)) from Subtype.ext e)).trans
            (baseChangeSnd_id c (u i)))
    have P := diag (pr₁ (f i) (f i)) (pullback.lift_fst _ _ _)
    have Q := diag (pr₂ (f i) (f i)) (pullback.lift_snd _ _ _)
    exact ⟨baseChangeSnd c a, P, Q, selfLaw c ε f M hM hH0 i P Q⟩

end Datum

/-- An isomorphism of descent data evaluated on a fixed chart. -/
def onChart {S : Scheme.{u}} {ι : Type w} {X : ι → Scheme.{u}} {g : ∀ i, X i ⟶ S}
    {A B : MOD.DescentData g} (e : A ≅ B) (i : ι) :
    (show (X i).Modules from A.obj i) ≅ (show (X i).Modules from B.obj i) := by
  let ev : MOD.DescentData g ⥤ (X i).Modules :=
    { obj := fun D => D.obj i
      map := fun a => a.hom i
      map_id := fun D => DescentData.id_hom D i
      map_comp := fun a b => DescentData.comp_hom a b i }
  exact ev.mapIso e

end AlgebraicGeometry.RelPicard.RigidifiedDescent
