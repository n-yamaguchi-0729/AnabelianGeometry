/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.RingTheory.Adjoin.FG
import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.CategoryTheory.Reassoc
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.Descent.FgSubalgebraHomPullback

/-! # Group laws over a directed union

A group word in three variables gives one morphism from the third fibre power.
Compare these morphisms along the diagram of coefficient rings, so every
identity can be imposed using the same eventual equality criterion.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AlgebraicGeometry.SubalgebraStages Opposite Filter

namespace GoodReductionJacobian.RelativeGroupLaw.WordDescent

section Points

variable {S X W V B C T U : Scheme.{u}}

abbrev Pt (f : X ⟶ S) (b : B ⟶ S) (t : T ⟶ B) :=
  SchemeHomOver t (pullback.snd f b)

abbrev product (w : W ⟶ S) (v : V ⟶ S) := pullback.fst w v ≫ w

abbrev cube (f : X ⟶ S) := product (product f f) f

abbrev Op (f : X ⟶ S) (w : W ⟶ S) (b : B ⟶ S) :=
  Pt f b (pullback.snd w b)

structure Table (f : X ⟶ S) (b : B ⟶ S) where
  unit : Op f (𝟙 S) b
  reverse : Op f f b
  times : Op f (product f f) b

variable {f : X ⟶ S} {w : W ⟶ S} {v : V ⟶ S} {b : B ⟶ S} {c : C ⟶ S}
  {t : T ⟶ B} {r : U ⟶ C}

def xy {s : T ⟶ S} (x : SchemeHomOver s w) (y : SchemeHomOver s v) :
    SchemeHomOver s (product w v) :=
  ⟨pullback.lift x.val y.val (x.property.trans y.property.symm),
    (pullback.lift_fst_assoc _ _ _ _).trans x.property⟩

def left {s : T ⟶ S} (p : SchemeHomOver s (product w v)) : SchemeHomOver s w :=
  ⟨p.val ≫ pullback.fst w v, (Category.assoc _ _ _).trans p.property⟩

def right {s : T ⟶ S} (p : SchemeHomOver s (product w v)) : SchemeHomOver s v :=
  ⟨p.val ≫ pullback.snd w v, by rw [Category.assoc, ← pullback.condition]; exact p.property⟩

def generic (w : W ⟶ S) (b : B ⟶ S) :
    SchemeHomOver (pullback.snd w b ≫ b) w :=
  ⟨pullback.fst w b, pullback.condition⟩

def coord (x : Pt f b t) := pullbackPoints b f t x

def runOp (a : Op f w b) (t : T ⟶ B) (x : SchemeHomOver (t ≫ b) w) : Pt f b t :=
  schemeHomOverComp (pullback.lift x.val t x.property) (pullback.lift_snd _ _ _) a

theorem run_coord (a : Op f w b) (x : SchemeHomOver (t ≫ b) w) :
    (coord (runOp a t x)).val = pullback.lift x.val t x.property ≫ (coord a).val :=
  Category.assoc _ _ _

def Table.one (D : Table f b) (t : T ⟶ B) : Pt f b t :=
  runOp D.unit t ⟨t ≫ b, Category.comp_id _⟩

def Table.inv (D : Table f b) (x : Pt f b t) := runOp D.reverse t (coord x)

def Table.mul (D : Table f b) (x y : Pt f b t) := runOp D.times t (xy (coord x) (coord y))

def Matches (ψ : U ⟶ T) (x : Pt f b t) (y : Pt f c r) : Prop :=
  ψ ≫ (coord x).val = (coord y).val

/-- The equation on the two coordinates of a map of test schemes. -/
structure Change (b : B ⟶ S) (c : C ⟶ S) where
  map : C ⟶ B
  comm : map ≫ b = c

def Change.pull (d : Change b c) (w : W ⟶ S) : pullback w c ⟶ pullback w b :=
  pullback.lift (pullback.fst w c) (pullback.snd w c ≫ d.map)
    (by rw [Category.assoc, d.comm, pullback.condition])

def Fits (d : Change b c) (a : Op f w b) (a' : Op f w c) : Prop :=
  d.pull w ≫ (coord a).val = (coord a').val

structure Compatible (d : Change b c) (D : Table f b) (E : Table f c) : Prop where
  unit : Fits d D.unit E.unit
  reverse : Fits d D.reverse E.reverse
  times : Fits d D.times E.times

variable {d : Change b c} {D : Table f b} {E : Table f c} {ψ : U ⟶ T}

theorem run_match {a : Op f w b} {a' : Op f w c} (h : Fits d a a')
    (ht : ψ ≫ t = r ≫ d.map) {x : SchemeHomOver (t ≫ b) w} {y : SchemeHomOver (r ≫ c) w}
    (hx : ψ ≫ x.val = y.val) : Matches ψ (runOp a t x) (runOp a' r y) := by
  have e : ψ ≫ pullback.lift x.val t x.property =
      pullback.lift y.val r y.property ≫ d.pull w := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hx, Category.assoc, Change.pull,
        pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ht, Category.assoc, Change.pull,
        pullback.lift_snd, pullback.lift_snd_assoc]
  unfold Matches
  rw [run_coord, run_coord, ← Category.assoc, e, Category.assoc, show
    d.pull w ≫ (coord a).val = (coord a').val from h]

theorem mul_match (h : Compatible d D E) (ht : ψ ≫ t = r ≫ d.map)
    {x y : Pt f b t} {x' y' : Pt f c r} (hx : Matches ψ x x') (hy : Matches ψ y y') :
    Matches ψ (D.mul x y) (E.mul x' y') := by
  unfold Table.mul
  apply run_match h.times ht
  apply pullback.hom_ext
  · simp only [Category.assoc, xy, pullback.lift_fst]
    exact hx
  · simp only [Category.assoc, xy, pullback.lift_snd]
    exact hy

inductive Word
  | x | y | z | e
  | neg : Word → Word
  | prod : Word → Word → Word

def Word.eval (D : Table f b) (x y z : Pt f b t) : Word → Pt f b t
  | .x => x
  | .y => y
  | .z => z
  | .e => D.one t
  | .neg a => D.inv (Word.eval D x y z a)
  | .prod a b' => D.mul (Word.eval D x y z a) (Word.eval D x y z b')

theorem eval_match (h : Compatible d D E) (ht : ψ ≫ t = r ≫ d.map)
    {x y z : Pt f b t} {x' y' z' : Pt f c r}
    (hx : Matches ψ x x') (hy : Matches ψ y y') (hz : Matches ψ z z') (a : Word) :
    Matches ψ (a.eval D x y z) (a.eval E x' y' z') := by
  induction a with
  | x => exact hx
  | y => exact hy
  | z => exact hz
  | e =>
    simp only [Word.eval, Table.one]
    apply run_match h.unit ht
    exact (Category.assoc ψ t b).symm.trans
      ((congrArg (· ≫ b) ht).trans ((Category.assoc _ _ _).trans (congrArg (r ≫ ·) d.comm)))
  | neg a ha =>
    simp only [Word.eval, Table.inv]
    apply run_match h.reverse ht
    exact ha
  | prod a a' ha ha' => exact mul_match h ht ha ha'

def Holds (D : Table f b) (a a' : Word) : Prop :=
  ∀ {T : Scheme.{u}} {t : T ⟶ B} (x y z : Pt f b t), a.eval D x y z = a'.eval D x y z

def test (D : Table f b) (a : Word) : Op f (cube f) b :=
  let p := generic (cube f) b
  let lift := (pullbackPoints b f (pullback.snd (cube f) b)).symm
  a.eval D (lift (left (left p))) (lift (right (left p))) (lift (right p))

theorem test_eval (h : Compatible d D E) (x y z : Pt f c r) (a : Word) :
    let p := xy (xy (coord x) (coord y)) (coord z)
    Matches (pullback.lift p.val r p.property ≫ d.pull (cube f)) (test D a)
      (a.eval E x y z) := by
  intro p
  let l := pullback.lift p.val r p.property
  have hl : (l ≫ d.pull (cube f)) ≫ pullback.snd _ _ = r ≫ d.map := by
    unfold l
    rw [Category.assoc, Change.pull, pullback.lift_snd, pullback.lift_snd_assoc]
  have hp : (l ≫ d.pull (cube f)) ≫ pullback.fst _ _ = p.val := by
    unfold l
    rw [Category.assoc, Change.pull, pullback.lift_fst, pullback.lift_fst]
  unfold test
  apply eval_match h hl
  · simp only [Matches, coord, Equiv.apply_symm_apply, left, generic, ← Category.assoc, hp]
    exact (congrArg (· ≫ pullback.fst f f) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _)
  · simp only [Matches, coord, Equiv.apply_symm_apply, right, left, generic, ← Category.assoc, hp]
    exact (congrArg (· ≫ pullback.snd f f) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_snd _ _ _)
  · simp only [Matches, coord, Equiv.apply_symm_apply, right, generic, ← Category.assoc, hp]
    exact pullback.lift_snd _ _ _

theorem test_change (h : Compatible d D E) (a : Word) :
    Fits d (test D a) (test E a) := by
  have ht : d.pull (cube f) ≫ pullback.snd _ _ = pullback.snd _ _ ≫ d.map :=
    pullback.lift_snd _ _ _
  have hp : d.pull (cube f) ≫ pullback.fst _ _ = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  change Matches (d.pull (cube f)) (test D a) (test E a)
  unfold test
  apply eval_match h ht
  · simp only [Matches, coord, Equiv.apply_symm_apply, left, generic, ← Category.assoc, hp]
  · simp only [Matches, coord, Equiv.apply_symm_apply, right, left, generic, ← Category.assoc, hp]
  · simp only [Matches, coord, Equiv.apply_symm_apply, right, generic, ← Category.assoc, hp]

def unchanged (b : B ⟶ S) : Change b b := ⟨𝟙 _, Category.id_comp _⟩

theorem compatible_self (D : Table f b) : Compatible (unchanged b) D D := by
  have e : ∀ {W : Scheme.{u}} (w : W ⟶ S), (unchanged b).pull w = 𝟙 _ := by
    intro W w
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
    · exact (pullback.lift_snd _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  constructor <;> unfold Fits <;> rw [e, Category.id_comp]

end Points

section Coefficients

variable {A₀ A : Type u} [CommRing A₀] [CommRing A] [Algebra A₀ A]
  {ι : Type u} [Preorder ι] (S : ι →o Subalgebra A₀ A)
  {X W : Scheme.{u}} {f : X ⟶ Spec (.of A₀)} {w : W ⟶ Spec (.of A₀)}

def projection (i : ι) : Change (specHom S i) (specHomTop (A := A)) :=
  ⟨specLeg S i, specLeg_specHom S i⟩

def inclusion {i j : ι} (h : i ≤ j) : Change (specHom S i) (specHom S j) :=
  ⟨specTrans S h, specTrans_specHom S h⟩

theorem projection_pull (i : ι) (w : W ⟶ Spec (.of A₀)) :
    (projection S i).pull w = leg S w i := by
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans (leg_fst S w i).symm
  · exact (pullback.lift_snd _ _ _).trans (leg_snd S w i).symm

theorem inclusion_pull {i j : ι} (h : i ≤ j) (w : W ⟶ Spec (.of A₀)) :
    (inclusion S h).pull w = SubalgebraStages.trans S w h := by
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans (trans_fst S w h).symm
  · exact (pullback.lift_snd _ _ _).trans (trans_snd S w h).symm

def extendOp {i j : ι} (h : i ≤ j) (a : Op f w (specHom S i)) : Op f w (specHom S j) :=
  (pullbackPoints _ f _).symm ⟨SubalgebraStages.trans S w h ≫ (coord a).val,
    by rw [Category.assoc, (coord a).property, trans_snd_assoc, specTrans_specHom S h]⟩

theorem coord_extend {i j : ι} (h : i ≤ j) (a : Op f w (specHom S i)) :
    (coord (extendOp S h a)).val = SubalgebraStages.trans S w h ≫ (coord a).val :=
  by
    unfold extendOp coord
    rw [Equiv.apply_symm_apply]

def extendTable {i j : ι} (h : i ≤ j) (D : Table f (specHom S i)) :
    Table f (specHom S j) :=
  ⟨extendOp S h D.unit, extendOp S h D.reverse, extendOp S h D.times⟩

theorem compatible_extend {i j : ι} (h : i ≤ j) (D : Table f (specHom S i)) :
    Compatible (inclusion S h) D (extendTable S h D) := by
  constructor <;> unfold Fits <;> dsimp only [extendTable] <;> rw [inclusion_pull, coord_extend]

theorem compatible_top {i j : ι} (h : i ≤ j) {D : Table f (specHom S i)}
    {E : Table f (specHomTop (A := A))} (e : Compatible (projection S i) D E) :
    Compatible (projection S j) (extendTable S h D) E := by
  have step : ∀ {W : Scheme.{u}} {w : W ⟶ Spec (.of A₀)} {a : Op f w (specHom S i)}
      {a' : Op f w (specHomTop (A := A))}, Fits (projection S i) a a' →
        Fits (projection S j) (extendOp S h a) a' := by
    intro W w a a' ha
    unfold Fits at ha ⊢
    rw [projection_pull] at ha
    rw [projection_pull, coord_extend, leg_trans_assoc, ha]
  exact ⟨step e.unit, step e.reverse, step e.times⟩

variable [IsDirected ι (· ≤ ·)] [Nonempty ι] (cover : ∀ a : A, ∃ i, a ∈ S i)

include cover in
theorem eventually_op [QuasiCompact w] [QuasiSeparated w] [LocallyOfFinitePresentation f]
    (a : Op f w (specHomTop (A := A))) :
    ∀ᶠ i in atTop, ∃ a' : Op f w (specHom S i), Fits (projection S i) a' a := by
  obtain ⟨i, g, eg, hg⟩ := descend_component S w cover f (coord a).val
    ((coord a).property.trans pullback.condition.symm)
  let p : SchemeHomOver (pullback.snd w (specHom S i.unop) ≫ specHom S i.unop) f :=
    ⟨g, hg.trans pullback.condition⟩
  let y := (pullbackPoints (specHom S i.unop) f (pullback.snd w _)).symm p
  have hy : coord y = p := (pullbackPoints _ _ _).apply_symm_apply _
  refine (eventually_ge_atTop i.unop).mono fun j h => ⟨extendOp S h y, ?_⟩
  unfold Fits
  rw [projection_pull, coord_extend, leg_trans_assoc, hy]
  exact eg

include cover in
theorem eventually_table [QuasiCompact f] [QuasiSeparated f] [LocallyOfFinitePresentation f]
    (E : Table f (specHomTop (A := A))) :
    ∃ i, ∃ D : Table f (specHom S i), Compatible (projection S i) D E := by
  obtain ⟨i, ⟨a, ha⟩, ⟨b, hb⟩, c, hc⟩ := ((eventually_op S cover E.unit).and
    ((eventually_op S cover E.reverse).and (eventually_op S cover E.times))).exists
  exact ⟨i, ⟨a, b, c⟩, ha, hb, hc⟩

include cover in
theorem eventually_holds [QuasiCompact f] [LocallyOfFinitePresentation f]
    {i : ι} {D : Table f (specHom S i)} {E : Table f (specHomTop (A := A))}
    (e : Compatible (projection S i) D E) (a b : Word) (h : Holds E a b) :
    ∀ᶠ j in atTop, ∀ hij : i ≤ j, Holds (extendTable S hij D) a b := by
  have he : test E a = test E b := by
    unfold test
    exact h _ _ _
  have atLimit : leg S (cube f) i ≫ (coord (test D a)).val =
      leg S (cube f) i ≫ (coord (test D b)).val := by
    rw [← projection_pull]
    have ha := test_change e a
    have hb := test_change e b
    unfold Fits at ha hb
    rw [ha, hb, he]
  let base : diagram S (cube f) ⟶ (Functor.const ιᵒᵖ).obj (Spec (.of A₀)) :=
    { app := fun j => pullback.fst (cube f) (specHom S j.unop) ≫ cube f
      naturality := fun _ _ g => (diagram_map_fst_assoc S (cube f) g (cube f)).trans
        (Category.comp_id _).symm }
  obtain ⟨j, u, hu⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (diagram S (cube f)) base f (cone S (cube f))
    (nonempty_isLimit_cone S cover (cube f)).some (i := op i)
    (coord (test D a)).val (coord (test D b)).val
    (pullback.condition.trans (coord (test D a)).property.symm)
    (pullback.condition.trans (coord (test D b)).property.symm) atLimit
  refine (eventually_ge_atTop j.unop).mono fun k hj hi => ?_
  intro T t x y z
  have eq : (inclusion S hi).pull (cube f) ≫ (coord (test D a)).val =
      (inclusion S hi).pull (cube f) ≫ (coord (test D b)).val := by
    rw [inclusion_pull, ← trans_comp S (cube f) u.unop.le hj, Category.assoc, Category.assoc]
    exact congrArg (SubalgebraStages.trans S (cube f) hj ≫ ·) hu
  have h₁ := test_eval (compatible_extend S hi D) x y z a
  have h₂ := test_eval (compatible_extend S hi D) x y z b
  apply (pullbackPoints _ f t).injective
  apply Subtype.ext
  dsimp only [Matches] at h₁ h₂
  rw [Category.assoc, eq] at h₁
  rw [Category.assoc] at h₂
  exact h₁.symm.trans h₂

end Coefficients

section Laws

variable {S X : Scheme.{u}} {R : Type u} [CommRing R] {f : X ⟶ S}
  {b : Spec (.of R) ⟶ S} {T : Scheme.{u}} {t : T ⟶ Spec (.of R)}
  (L : RelativeGroupLaw R (pullback.snd f b))

def recordLaw : Table f b where
  unit := L.one _
  reverse := L.inv _ ⟨𝟙 _, Category.id_comp _⟩
  times :=
    let p := generic (product f f) b
    let α := (pullbackPoints b f (pullback.snd (product f f) b)).symm
    L.mul _ (α (left p)) (α (right p))

theorem record_one (t : T ⟶ Spec (.of R)) : (recordLaw L).one t = L.one t :=
  L.one_natural (pullback.snd (𝟙 S) b) t _
    (pullback.lift_snd (f := 𝟙 S) (g := b) (t ≫ b) t (Category.comp_id _))

theorem record_inv (x : Pt f b t) : (recordLaw L).inv x = L.inv t x := by
  let l := pullback.lift (coord x).val t (coord x).property
  have hl : l ≫ pullback.snd f b = t := pullback.lift_snd _ _ _
  have e : schemeHomOverComp l hl (⟨𝟙 _, Category.id_comp _⟩ : Pt f b (pullback.snd f b)) = x := by
    apply Subtype.ext
    change l ≫ 𝟙 _ = x.val
    rw [Category.comp_id]
    exact congrArg Subtype.val ((pullbackPoints b f t).symm_apply_apply x)
  exact (L.inv_natural _ _ l hl _).trans (congrArg (L.inv t) e)

theorem record_mul (x y : Pt f b t) : (recordLaw L).mul x y = L.mul t x y := by
  let p := generic (product f f) b
  let α := pullbackPoints b f (pullback.snd (product f f) b)
  let q := xy (coord x) (coord y)
  let l := pullback.lift q.val t q.property
  have hl : l ≫ pullback.snd (product f f) b = t := pullback.lift_snd _ _ _
  have point : ∀ (z : Pt f b t) (a : SchemeHomOver (pullback.snd (product f f) b ≫ b) f),
      l ≫ a.val = (coord z).val → schemeHomOverComp l hl (α.symm a) = z := by
    intro z a e
    apply (pullbackPoints b f t).injective
    apply Subtype.ext
    change (l ≫ pullback.lift a.val _ a.property) ≫ pullback.fst _ _ = _
    rw [Category.assoc, pullback.lift_fst]
    exact e
  have hx := point x (left p) (by
    exact (pullback.lift_fst_assoc q.val t q.property (pullback.fst f f)).trans
      (pullback.lift_fst _ _ _))
  have hy := point y (right p) (by
    exact (pullback.lift_fst_assoc q.val t q.property (pullback.snd f f)).trans
      (pullback.lift_snd _ _ _))
  exact (L.mul_natural _ _ l hl _ _).trans (congrArg₂ (L.mul t) hx hy)

structure Identities (D : Table f b) : Prop where
  assoc : Holds D (.prod (.prod .x .y) .z) (.prod .x (.prod .y .z))
  unitLeft : Holds D (.prod .e .x) .x
  unitRight : Holds D (.prod .x .e) .x
  cancel : Holds D (.prod (.neg .x) .x) .e

theorem record_identities : Identities (recordLaw L) where
  assoc := by
    intro T t x y z
    simp only [Word.eval, record_mul, L.mul_assoc]
  unitLeft := by
    intro T t x y z
    simp only [Word.eval, record_mul, record_one, L.one_mul]
  unitRight := by
    intro T t x y z
    simp only [Word.eval, record_mul, record_one, L.mul_one]
  cancel := by
    intro T t x y z
    simp only [Word.eval, record_mul, record_inv, record_one, L.inv_mul_cancel]

def realize (D : Table f b) (h : Identities D) : RelativeGroupLaw R (pullback.snd f b) where
  mul _ x y := D.mul x y
  one t := D.one t
  inv _ x := D.inv x
  mul_assoc _ x y z := h.assoc x y z
  one_mul _ x := h.unitLeft x x x
  mul_one _ x := h.unitRight x x x
  inv_mul_cancel _ x := h.cancel x x x
  mul_natural t t' ψ hψ x y := by
    have e : ψ ≫ t = t' ≫ (unchanged b).map := hψ.trans (Category.comp_id _).symm
    have hx : Matches ψ x (schemeHomOverComp ψ hψ x) := (Category.assoc _ _ _).symm
    have hy : Matches ψ y (schemeHomOverComp ψ hψ y) := (Category.assoc _ _ _).symm
    apply (pullbackPoints b f t').injective
    exact Subtype.ext ((Category.assoc _ _ _).trans (mul_match (compatible_self D) e hx hy))

end Laws

section Selection

variable {A₀ A : Type u} [CommRing A₀] [CommRing A] [Algebra A₀ A]
  {ι : Type u} [SemilatticeSup ι] [Nonempty ι] (S : ι →o Subalgebra A₀ A)
  (cover : ∀ a : A, ∃ i, a ∈ S i)
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A₀)}
  [QuasiCompact f] [QuasiSeparated f] [LocallyOfFinitePresentation f]
  (L : RelativeGroupLaw A (pullback.snd f specHomTop))

include cover in
theorem choose_stage :
    ∃ i, ∃ D : Table f (specHom S i), Identities D ∧
      Compatible (projection S i) D (recordLaw L) ∧
      (L.IsCommutative → Holds D (.prod .x .y) (.prod .y .x)) := by
  obtain ⟨i, D, e⟩ := eventually_table S cover (recordLaw L)
  have comm : ∀ᶠ j in atTop, ∀ h : i ≤ j, L.IsCommutative →
      Holds (extendTable S h D) (.prod .x .y) (.prod .y .x) := by
    by_cases hc : L.IsCommutative
    · have hall : Holds (recordLaw L) (.prod .x .y) (.prod .y .x) := by
        intro T t x y z
        exact (record_mul L x y).trans ((hc t x y).trans (record_mul L y x).symm)
      exact (eventually_holds S cover e _ _ hall).mono fun _ h k _ => h k
    · exact Eventually.of_forall fun _ _ h => (hc @h).elim
  have h := record_identities L
  obtain ⟨j, hj, ha, hl, hr, hi, hc⟩ := ((eventually_ge_atTop i).and
    ((eventually_holds S cover e _ _ h.assoc).and
      ((eventually_holds S cover e _ _ h.unitLeft).and
        ((eventually_holds S cover e _ _ h.unitRight).and
          ((eventually_holds S cover e _ _ h.cancel).and comm))))).exists
  exact ⟨j, extendTable S hj D, ⟨ha hj, hl hj, hr hj, hi hj⟩, compatible_top S hj e, hc hj⟩

end Selection

end GoodReductionJacobian.RelativeGroupLaw.WordDescent

namespace GoodReductionJacobian.RelativeGroupLaw

open WordDescent

section Final

variable {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀))
  [QuasiCompact f] [QuasiSeparated f] [LocallyOfFinitePresentation f]
  (L : RelativeGroupLaw A (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A)))))

/-- Descend the group structure and commutativity to finitely many coefficients. -/
public theorem exists_fg_subalgebra_relativeGroupLaw_pullback_snd_of_locallyOfFinitePresentation
    (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ (Lₜ : RelativeGroupLaw ↥T (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀
        ↥T)))))
        (c : pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶
          pullback (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))))
            (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))))
        (_ : IsIso c)
        (hc : c ≫ pullback.snd _ _ = pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀
          A))))
        (_ : c ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
          pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A)))),
        (∀ {T' : Scheme.{u}} (t : T' ⟶ Spec (CommRingCat.of A))
            (x y : SchemeHomOver t (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀
              A))))),
          (L.mul t x y).val ≫ c =
            ((Lₜ.baseChange (Spec.map (CommRingCat.ofHom (algebraMap ↥T A)))).mul t
              ⟨x.val ≫ c, by erw [Category.assoc, hc, x.property]⟩
              ⟨y.val ≫ c, by erw [Category.assoc, hc,
                y.property]⟩).val) ∧
        (L.IsCommutative → Lₜ.IsCommutative) := by
  classical
  let S := finsetStages (A₀ := A₀) s
  obtain ⟨i, D, h, e, comm⟩ := choose_stage S (mem_some_finsetStages s) L
  let sq := isPullback_leg S f i
  let c := sq.isoPullback.hom
  have hc : c ≫ pullback.snd _ _ = pullback.snd f specHomTop := sq.isoPullback_hom_snd
  have cf : c ≫ pullback.fst _ _ = leg S f i := sq.isoPullback_hom_fst
  have cp : c ≫ pullback.fst _ _ ≫ pullback.fst _ _ = pullback.fst f specHomTop :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) cf).trans (leg_fst S f i))
  refine ⟨S i, fg_finsetStages s i, subset_finsetStages s i, realize D h, c,
    (show IsIso sq.isoPullback.hom from inferInstance), hc, cp, ?_,
    fun hL {_} t x y => comm hL x y x⟩
  intro T t x y
  let lift : Pt f (specHomTop (A := A)) t →
      Pt (pullback.snd f (specHom S i)) (specLeg S i) t :=
    fun z => ⟨z.val ≫ c, (Category.assoc _ _ _).trans ((congrArg (z.val ≫ ·) hc).trans z.property)⟩
  have point (z : Pt f (specHomTop (A := A)) t) :
      Matches (𝟙 T) (baseChangePointToBase (specLeg S i) (lift z)) z := by
    change 𝟙 T ≫ ((z.val ≫ c) ≫ pullback.fst _ _) ≫ pullback.fst _ _ =
      z.val ≫ pullback.fst _ _
    rw [Category.id_comp, Category.assoc, Category.assoc, cp]
  have eq := mul_match e (show 𝟙 T ≫ (t ≫ specLeg S i) = t ≫ (projection S i).map from
    Category.id_comp _) (point x) (point y)
  rw [record_mul] at eq
  change (L.mul t x y).val ≫ c =
    (((realize D h).baseChange (specLeg S i)).mul t (lift x) (lift y)).val
  apply pullback.hom_ext
  · rw [Category.assoc, cf, inverseImage_mul_fst]
    apply pullback.hom_ext
    · rw [Category.assoc, leg_fst]
      exact ((Category.id_comp _).symm.trans eq).symm
    · rw [Category.assoc, leg_snd, ← Category.assoc, (L.mul t x y).property]
      exact ((realize D h).mul _ _ _).property.symm
  · rw [Category.assoc, hc, (L.mul t x y).property, inverseImage_mul_snd]

end Final

end GoodReductionJacobian.RelativeGroupLaw
