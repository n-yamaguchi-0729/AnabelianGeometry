/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import StacksFrontier.CategoryTheory.Sites.Descent.StackForTransitivity
import StacksFrontier.CategoryTheory.Sites.Descent.OfBaseChange
import StacksFrontier.CategoryTheory.Sites.Descent.OfRefinement

/-!
# Effectivity via an enlarged covering family

Adjoin the original morphism to the cover. On this extra member the
descent datum already has a canonical solution. On any overlap meeting
that member there is an actual lift to the original source. On the
other overlaps only descent of morphisms between objects satisfying
the chosen predicate is needed. Use Stacks' comparisons of solutions,
then apply the refinement criterion (Stacks 0GEA) to the enlarged family.
-/

open CategoryTheory Opposite CategoryTheory.Limits

namespace CategoryTheory.Pseudofunctor.DescentData

open LocallyDiscreteOpToCat StackTransitivity

universe t v' u' v u

section

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  {S X A B Z : C} {f : X ⟶ S} {D : F.DescentData (fun _ : Unit => f)}
  {g : A ⟶ S} {h : B ⟶ S}
  (s : Sol (fun _ : Unit => f) D g) (t : Sol (fun _ : Unit => f) D h)
  (a : Z ⟶ A) (b : Z ⟶ B)

private noncomputable def through (e : Z ⟶ X) (ha : e ≫ f = a ≫ g) (hb : e ≫ f = b ≫ h) :
    (F.map a.op.toLoc).toFunctor.obj s.obj ⟶ (F.map b.op.toLoc).toFunctor.obj t.obj :=
  σ s t (i := ()) (pullback.lift e a ha) (pullback.lift e b hb) a b e
    (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)

private theorem restrict_through (e : Z ⟶ X) (ha : e ≫ f = a ≫ g) (hb : e ≫ f = b ≫ h)
    {W : C} (w : W ⟶ Z) (u : W ⟶ A) (v : W ⟶ B) (hu : w ≫ a = u) (hv : w ≫ b = v)
    (d : W ⟶ X) (hd : d ≫ f = u ≫ g) (hd' : d ≫ f = v ≫ h) :
    pullHom (through s t a b e ha hb) w u v hu hv = through s t u v d hd hd' := by
  unfold through
  rw [pullHom_σ]
  exact σ_indep s t _ _ _ _ u v (hd.symm.trans hd') _ _ _ _ _ _ _ _ _ _

/-- A transition must give the canonical comparison on every test admitting a lift. -/
private def Agrees
    (φ : (F.map a.op.toLoc).toFunctor.obj s.obj ⟶ (F.map b.op.toLoc).toFunctor.obj t.obj) : Prop :=
  ∀ ⦃W : C⦄ (w : W ⟶ Z) (u : W ⟶ A) (v : W ⟶ B) (hu : w ≫ a = u) (hv : w ≫ b = v)
    (d : W ⟶ X) (hd : d ≫ f = u ≫ g) (hd' : d ≫ f = v ≫ h),
    pullHom φ w u v hu hv = through s t u v d hd hd'

private theorem comparison (eq : a ≫ g = b ≫ h)
    (enough : (∃ e : Z ⟶ X, e ≫ f = a ≫ g) ∨
      Function.Bijective ((F.toDescentData (fun _ : Unit => pullback.snd f (a ≫ g))).map :
        ((F.map a.op.toLoc).toFunctor.obj s.obj ⟶ (F.map b.op.toLoc).toFunctor.obj t.obj) → _)) :
    ∃! φ, Agrees s t a b φ := by
  rcases enough with ⟨e, he⟩ | bij
  · refine ⟨through s t a b e he (he.trans eq),
      fun {_} => restrict_through s t a b e he (he.trans eq), ?_⟩
    intro ψ hψ
    have id := hψ (𝟙 Z) a b (Category.id_comp _) (Category.id_comp _) e he (he.trans eq)
    rwa [pullHom_id] at id
  let p := pullback.snd f (a ≫ g)
  let r := pullback.fst f (a ≫ g)
  have ra : r ≫ f = (p ≫ a) ≫ g := by rw [Category.assoc]; exact pullback.condition
  have rb : r ≫ f = (p ≫ b) ≫ h := by
    exact ra.trans ((Category.assoc _ _ _).trans
      ((congrArg (p ≫ ·) eq).trans (Category.assoc _ _ _).symm))
  let θ := through s t (p ≫ a) (p ≫ b) r ra rb
  let M := (F.map a.op.toLoc).toFunctor.obj s.obj
  let N := (F.map b.op.toLoc).toFunctor.obj t.obj
  let c := (F.mapComp' a.op.toLoc p.op.toLoc (p ≫ a).op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).inv.toNatTrans.app s.obj ≫
    θ ≫ (F.mapComp' b.op.toLoc p.op.toLoc (p ≫ b).op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app t.obj
  have compat : Presieve.Arrows.Compatible (F.presheafHom M N)
      (X := fun _ : Unit => Over.mk p) (B := Over.mk (𝟙 Z))
      (fun _ => Over.homMk p) (fun _ => c) := by
    intro i j T l m _
    change pullHom c l.left T.hom T.hom (Over.w l) (Over.w l) =
      pullHom c m.left T.hom T.hom (Over.w m) (Over.w m)
    unfold c
    rw [pullHom_mapComp'_conj, pullHom_mapComp'_conj]
    have left : (l.left ≫ r) ≫ f = (T.hom ≫ a) ≫ g := by
      have over : l.left ≫ p = T.hom := Over.w l
      rw [Category.assoc, ra, ← Category.assoc, ← Category.assoc, over]
    have right : (l.left ≫ r) ≫ f = (T.hom ≫ b) ≫ h := by
      rw [left, Category.assoc, eq, Category.assoc]
    unfold θ
    rw [restrict_through s t _ _ r ra rb l.left _ _ _ _ _ left right,
        restrict_through s t _ _ r ra rb m.left _ _ _ _ _ left right]
  obtain ⟨φ, φeq⟩ := bij.2
    (subtypeCompatibleHomEquiv F (fun _ : Unit => p) (M := M) (N := N) ⟨_, compat⟩)
  have component : (F.map p.op.toLoc).toFunctor.map φ = c :=
    congrArg (fun α => Hom.hom α ()) φeq
  have value : pullHom φ p (p ≫ a) (p ≫ b) rfl rfl = θ := by
    simp only [pullHom, component, c, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc,
      Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]
  refine ⟨φ, ?_, ?_⟩
  · intro W w u v hu hv d hd hd'
    let l := pullback.lift d w (show d ≫ f = w ≫ a ≫ g by rw [hd, ← hu, Category.assoc])
    have hl : l ≫ p = w := pullback.lift_snd _ _ _
    have lu : l ≫ (p ≫ a) = u := by rw [← Category.assoc, hl, hu]
    have lv : l ≫ (p ≫ b) = v := by rw [← Category.assoc, hl, hv]
    have test := restrict_through s t (p ≫ a) (p ≫ b) r ra rb l u v lu lv d hd hd'
    change pullHom θ l u v lu lv = _ at test
    rw [← value, pullHom_pullHom] at test
    exact (pullHom_congr φ hl.symm u v hu hv).trans test
  · intro ψ hψ
    apply bij.1
    apply hom_ext
    intro i
    exact map_eq_map_of_pullHom_eq p _ _ rfl rfl
      ((hψ p _ _ rfl rfl r ra rb).trans value.symm)

end

section

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  {S X : C} {f : X ⟶ S} {D : F.DescentData (fun _ : Unit => f)}
  {ι : Type t} {U : ι → C} (u : ∀ i, U i ⟶ S)

/-- Restriction to a subfamily reflects effectivity when the subfamily descends
objects and all its base changes descend morphisms. -/
private theorem effective_enlargement
    (hS : F.IsStackFor (Presieve.ofArrows U u))
    (hZ : ∀ ⦃Z : C⦄ (z : Z ⟶ S), F.IsPrestackFor
      (Presieve.ofArrows (fun i => pullback z (u i)) (fun i => pullback.fst z (u i))))
    {κ : Type t} {Y : κ → C} (v : ∀ j, Y j ⟶ S)
    (α : ι → κ) (l : ∀ i, U i ⟶ Y (α i)) (w : ∀ i, l i ≫ v (α i) = u i)
    (E : F.DescentData v) :
    ∃ L, Nonempty ((F.toDescentData v).obj L ≅ E) := by
  let cover : PreZeroHypercover.{t} S := { I₀ := ι, X := U, f := u }
  have descent {Z T : C} (z : Z ⟶ S) (a : Z ⟶ T) (M N : F.obj (.mk (op T))) :
      Presieve.IsSheafFor (F.presheafHom M N) (refSieve u a z).arrows := by
    refine (F.isPrestackFor_iff_isSheafFor' (Sieve.pullback z (Sieve.ofArrows U u))).mp ?_ M N a
    change F.IsPrestackFor (Sieve.pullback z (Sieve.ofArrows cover.X cover.f)).arrows
    rw [← cover.ofArrows_pullback₁ z, Sieve.ofArrows, IsPrestackFor_generate_iff]
    exact hZ z
  obtain ⟨ff⟩ := nonempty_fullyFaithful_pullFunctor (F := F) (f := v) (f' := u)
    (α := α) (p' := l) w (fun _ _ j => descent (v j) (𝟙 _) _ _)
    (fun i j => ChosenPullback.ofHasPullback (v i) (v j))
    (fun _ _ i j => (descent (pullback.fst (v i) (v j) ≫ v i)
      (pullback.fst (v i) (v j)) _ _).isSeparatedFor)
  let R := pullFunctor F (f := v) (p := 𝟙 S) (f' := u) (α := α) (p' := l)
    (w_comp_id (f := v) (f' := u) (α := α) (p' := l) w)
  have : (F.toDescentData u).IsEquivalence := (F.isStackFor_ofArrows_iff u).mp hS
  let L := (F.toDescentData u).objPreimage (R.obj E)
  let ε : F.toDescentData v ⋙ R ≅ F.toDescentData u :=
    toDescentDataCompPullFunctorIso F _ ≪≫
      Functor.isoWhiskerRight (Cat.Hom.toNatIso (F.mapId _)) _ ≪≫ Functor.leftUnitor _
  exact ⟨L, ⟨ff.preimageIso (X := (F.toDescentData v).obj L) (Y := E)
    (ε.app L ≪≫ (F.toDescentData u).objObjPreimageIso (R.obj E))⟩⟩

/-- Local comparisons satisfying the lifted test form descent data. -/
private theorem assemble {P : ∀ ⦃Z : C⦄, F.obj (.mk (op Z)) → Prop}
    (hP : ∀ ⦃Z Z' : C⦄ (g : Z' ⟶ Z) (M : F.obj (.mk (op Z))), P M →
      P ((F.map g.op.toLoc).toFunctor.obj M))
    (hf : ∀ ⦃Z : C⦄ (z : Z ⟶ S) (M N : F.obj (.mk (op Z))), P M → P N →
      Function.Bijective ((F.toDescentData (fun _ : Unit => pullback.snd f z)).map : (M ⟶ N) → _))
    (s : ∀ i, Sol (fun _ : Unit => f) D (u i))
    (hs : ∀ i, (∃ d : U i ⟶ X, d ≫ f = u i) ∨ P (s i).obj) :
    ∃ (E : F.DescentData u) (_eq : E.obj = fun i => (s i).obj),
      ∀ i j ⦃Z : C⦄ (q : Z ⟶ S) (a : Z ⟶ U i) (b : Z ⟶ U j)
        (ha : a ≫ u i = q) (hb : b ≫ u j = q),
        ∃ φ, Agrees (s i) (s j) a b φ ∧ HEq (E.hom q a b ha hb) φ := by
  have glue (i j : ι) (Z : C) (q : Z ⟶ S) (a : Z ⟶ U i) (b : Z ⟶ U j)
      (ha : a ≫ u i = q) (hb : b ≫ u j = q) :
      ∃! φ, Agrees (s i) (s j) a b φ := by
    apply comparison _ _ _ _ (ha.trans hb.symm)
    rcases hs i with ⟨d, hd⟩ | hi
    · exact Or.inl ⟨a ≫ d, by rw [Category.assoc, hd]⟩
    rcases hs j with ⟨d, hd⟩ | hj
    · exact Or.inl ⟨b ≫ d, by rw [Category.assoc, hd, hb, ha]⟩
    exact Or.inr (hf _ _ _ (hP a _ hi) (hP b _ hj))
  let transition := fun i j Z q a b ha hb => (glue i j Z q a b ha hb).exists.choose
  have test (i j : ι) (Z : C) (q : Z ⟶ S) (a : Z ⟶ U i) (b : Z ⟶ U j)
      (ha : a ≫ u i = q) (hb : b ≫ u j = q) :
      Agrees (s i) (s j) a b (transition i j Z q a b ha hb) :=
    (glue i j Z q a b ha hb).exists.choose_spec
  refine ⟨{
    obj := fun i => (s i).obj
    hom := fun Z q i j => transition i j Z q
    pullHom_hom := ?_
    hom_self := ?_
    hom_comp := ?_ }, rfl,
    fun i j Z q a b ha hb => ⟨_, test i j Z q a b ha hb, HEq.rfl⟩⟩
  · intro Z' Z k q q' hq i j a b ha hb a' b' h₁ h₂
    have ha' : a' ≫ u i = q' := by rw [← h₁, Category.assoc, ha, hq]
    have hb' : b' ≫ u j = q' := by rw [← h₂, Category.assoc, hb, hq]
    refine (glue i j Z' q' a' b' ha' hb').unique ?_ (test i j Z' q' a' b' ha' hb')
    intro W w x y hx hy d hd hd'
    rw [pullHom_pullHom]
    exact test i j Z q a b ha hb (w ≫ k) x y (by rw [Category.assoc, h₁, hx])
      (by rw [Category.assoc, h₂, hy]) d hd hd'
  · intro Z q i a ha
    refine (glue i i Z q a a ha ha).unique (test i i Z q a a ha ha) ?_
    intro W w x y hx hy d hd hd'
    subst x y
    rw [pullHom_id_eq_id]
    unfold through
    exact (σ_self _ _ _ _ _ _).symm
  · intro Z q i j k a b c ha hb hc
    refine (glue i k Z q a c ha hc).unique ?_ (test i k Z q a c ha hc)
    intro W w x z hx hz d hd hd'
    have mid : d ≫ f = (w ≫ b) ≫ u j := by
      rw [hd, ← hx, Category.assoc, ha, Category.assoc, hb]
    rw [pullHom_comp _ _ _ _ (w ≫ b) _ hx rfl hz,
      test i j Z q a b ha hb w x _ hx rfl d hd mid,
      test j k Z q b c hb hc w _ z rfl hz d mid hd']
    unfold through
    exact σ_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end

private theorem original_transition {C : Type u} [Category.{v} C] [HasPullbacks C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
    {S X Z : C} {f : X ⟶ S} (D : F.DescentData (fun _ : Unit => f))
    (q : Z ⟶ S) (a b : Z ⟶ X) (ha : a ≫ f = q) (hb : b ≫ f = q)
    (φ : (F.map a.op.toLoc).toFunctor.obj (D.obj ()) ⟶
      (F.map b.op.toLoc).toFunctor.obj (D.obj ()))
    (test : Agrees (can (D := D) ()) (can (D := D) ()) a b φ) :
    φ = D.hom q a b ha hb := by
  have seen := test (𝟙 Z) a b (Category.id_comp a) (Category.id_comp b) a rfl (ha.trans hb.symm)
  rw [pullHom_id, through, σ, can_eH, can_eI] at seen
  rw [seen]
  let x := pullback.lift a a (show a ≫ f = a ≫ f from rfl)
  let y := pullback.lift a b (show a ≫ f = b ≫ f from ha.trans hb.symm)
  let p := pullback.snd f f
  let r := pullback.fst f f
  have first : x ≫ p = a := pullback.lift_snd _ _ _
  have last : y ≫ p = b := pullback.lift_snd _ _ _
  rw [D.pullHom_hom x (p ≫ f) q (by rw [← Category.assoc, first, ha])
        (i₁ := ()) (i₂ := ()) p r rfl pullback.condition a a first (pullback.lift_fst _ _ _),
      D.pullHom_hom y (p ≫ f) q (by rw [← Category.assoc, last, hb])
        (i₁ := ()) (i₂ := ()) r p pullback.condition rfl a b (pullback.lift_fst _ _ _) last,
      D.hom_comp]

public theorem exists_iso_toDescentData_obj_of_isStackFor_of_forall_exists_iso_pullFunctor_obj
    {C : Type u} [Category.{v} C] [HasPullbacks C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})
    (P : ∀ ⦃Z : C⦄, F.obj (.mk (op Z)) → Prop)
    (hP : ∀ ⦃Z Z' : C⦄ (g : Z' ⟶ Z) (M : F.obj (.mk (op Z))), P M → P ((F.map
      g.op.toLoc).toFunctor.obj M))
    (hP' : ∀ ⦃Z : C⦄ (M N : F.obj (.mk (op Z))), Nonempty (M ≅ N) → P M → P N)
    {S X : C} (f : X ⟶ S) {ι : Type t} {U : ι → C} (u : ∀ i, U i ⟶ S)
    (hS : F.IsStackFor (Presieve.ofArrows U u))
    (hZ : ∀ ⦃Z : C⦄ (z : Z ⟶ S),
      F.IsPrestackFor (Presieve.ofArrows (fun i => pullback z (u i)) (fun i => pullback.fst z (u
        i))))
    (hf : ∀ ⦃Z : C⦄ (z : Z ⟶ S) (M N : F.obj (.mk (op Z))), P M → P N →
      Function.Bijective ((F.toDescentData (fun _ : Unit => pullback.snd f z)).map : (M ⟶ N) → _))
    (D : F.DescentData (fun _ : Unit => f))
    (hD : ∀ i, ∃ L : F.obj (.mk (op (U i))), P L ∧
      Nonempty ((F.toDescentData (fun _ : Unit => pullback.snd f (u i))).obj L ≅
        (Pseudofunctor.DescentData.pullFunctor F (f := fun _ : Unit => f) (p := u i)
          (f' := fun _ : Unit => pullback.snd f (u i)) (α := fun j => j) (p' := fun _ =>
            pullback.fst f (u i))
          (fun _ => pullback.condition)).obj D)) :
    ∃ L : F.obj (.mk (op S)), (∀ i, P ((F.map (u i).op.toLoc).toFunctor.obj L)) ∧
      Nonempty ((F.toDescentData (fun _ : Unit => f)).obj L ≅ D) := by
  classical
  choose L property iso using hD
  let V : Option ι → C := fun j => j.elim X U
  let v : ∀ j, V j ⟶ S := fun j => Option.rec (motive := fun j => V j ⟶ S) f u j
  let s : ∀ j, Sol (fun _ : Unit => f) D (v j) :=
    fun j => Option.rec (motive := fun j => Sol (fun _ : Unit => f) D (v j))
      (can (D := D) ()) (fun i => ⟨L i, (iso i).some⟩) j
  have good (j : Option ι) : (∃ d : V j ⟶ X, d ≫ f = v j) ∨ P (s j).obj := by
    cases j with
    | none => exact Or.inl ⟨𝟙 X, Category.id_comp _⟩
    | some i => exact Or.inr (property i)
  obtain ⟨E, eq, compare⟩ := assemble v (P := P) hP hf s good
  obtain ⟨M, ⟨ε⟩⟩ := effective_enlargement u hS hZ v some (fun i => 𝟙 (U i))
    (fun i => Category.id_comp (u i)) E
  rcases E with ⟨obj, hom, pull, self, comp⟩
  change obj = _ at eq
  subst obj
  let part (j : Option ι) : (F.map (v j).op.toLoc).toFunctor.obj M ≅ (s j).obj :=
    { hom := ε.hom.hom j
      inv := ε.inv.hom j
      hom_inv_id := congrArg (fun h => Hom.hom h j) ε.hom_inv_id
      inv_hom_id := congrArg (fun h => Hom.hom h j) ε.inv_hom_id }
  refine ⟨M, fun i => hP' _ _ ⟨(part (some i)).symm⟩ (property i),
    ⟨isoMk (fun _ => part none) ?_⟩⟩
  intro Z q i j a b ha hb
  cases i
  cases j
  obtain ⟨φ, test, same⟩ := compare none none q a b ha hb
  have transition : hom q (i₁ := none) (i₂ := none) a b ha hb = φ := eq_of_heq same
  rw [← original_transition D q a b ha hb φ test, ← transition]
  exact ε.hom.comm q (i₁ := none) (i₂ := none) a b ha hb

end CategoryTheory.Pseudofunctor.DescentData
