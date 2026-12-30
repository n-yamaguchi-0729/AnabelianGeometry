/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Configuration.Avoid

/-!
# The relative scheme of ordered configurations

For a separated morphism and a finite label type we remove the partial
diagonals from the relative power. The resulting open subscheme represents
ordered disjoint sections on all test schemes over the base. The empty
configuration and the case of a single label are allowed.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Configuration

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

variable {S : Scheme.{u}} (X : Over S) [IsSeparated X.hom] (ι : Type v) [Finite ι]

/-- The relative power before removing the partial diagonals. -/
abbrev Power (X : Over S) (ι : Type v) [Finite ι] := ∏ᶜ fun _ : ι => X

/-- The open complement of the partial diagonals in the relative power. -/
def locus : (Power X ι).left.Opens :=
  away (fun p : {p : ι × ι // p.1 ≠ p.2} => Pi.π (fun _ : ι => X) p.val.1)
    (fun p => Pi.π (fun _ : ι => X) p.val.2)

/-- The scheme of ordered configurations in a separated family. -/
def space : Over S := openPart (Power X ι) (locus X ι)

/-- Open immersion of configurations into the relative power. -/
abbrev toPower : space X ι ⟶ Power X ι := inclusion (locus X ι)

instance : IsOpenImmersion (toPower X ι).left :=
  inferInstanceAs (IsOpenImmersion (inclusion (locus X ι)).left)

instance : Mono (toPower X ι) := inferInstanceAs (Mono (inclusion (locus X ι)))

/-- Read a particular label of the universal configuration. -/
def eval (i : ι) : space X ι ⟶ X := toPower X ι ≫ Pi.π (fun _ : ι => X) i

variable {X ι} {T U : Over S}

theorem range_subset_locus_iff (p : T ⟶ Power X ι) :
    Set.range p.left ⊆ locus X ι ↔
      Pairwise fun i j => Apart (p ≫ Pi.π (fun _ : ι => X) i) (p ≫ Pi.π (fun _ : ι => X) j) := by
  rw [locus, range_subset_away_iff]
  exact ⟨fun h i j hij => h ⟨(i, j), hij⟩, fun h p => h p.property⟩

theorem eval_apart (p : T ⟶ space X ι) :
    Pairwise fun i j => Apart (p ≫ eval X ι i) (p ≫ eval X ι j) := by
  intro i j h
  rw [eval, eval, ← Category.assoc, ← Category.assoc]
  exact (range_subset_locus_iff (p ≫ toPower X ι)).mp (range_comp_inclusion (locus X ι) p) h

/-- A configuration in the family determines a classifying map into the open subscheme. -/
def lift (s : Tuple T X ι) : T ⟶ space X ι :=
  openLift (locus X ι) (Pi.lift (f := fun _ : ι => X) s.val) (by
    apply (range_subset_locus_iff _).mpr
    intro i j h
    rw [Pi.lift_comp_π, Pi.lift_comp_π]
    exact s.property h)

theorem lift_toPower (s : Tuple T X ι) :
    lift s ≫ toPower X ι = Pi.lift (f := fun _ : ι => X) s.val :=
  openLift_inclusion _ _ _

theorem lift_eval (s : Tuple T X ι) (i : ι) : lift s ≫ eval X ι i = s.val i := by
  rw [eval, ← Category.assoc, lift_toPower, Pi.lift_comp_π]

theorem hom_ext {p q : T ⟶ space X ι} (h : ∀ i, p ≫ eval X ι i = q ≫ eval X ι i) : p = q := by
  apply (cancel_mono (toPower X ι)).mp
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, Category.assoc]
  exact h i

/-- Universal property in terms of maps to the original family. -/
def tupleEquiv (T X : Over S) [IsSeparated X.hom] (ι : Type v) [Finite ι] :
    (T ⟶ space X ι) ≃ Tuple T X ι where
  toFun p := ⟨fun i => p ≫ eval X ι i, eval_apart p⟩
  invFun := lift
  left_inv _ := hom_ext fun i => lift_eval _ i
  right_inv s := Subtype.ext (funext fun i => lift_eval s i)

/-- The relative configuration scheme represents disjoint sections of the
base changed family. No reducedness or field assumption is used. -/
def homEquiv (T X : Over S) [IsSeparated X.hom] (ι : Type v) [Finite ι] :
    (T ⟶ space X ι) ≃ Sections T X ι :=
  (tupleEquiv T X ι).trans (sectionsEquiv T X ι)

theorem homEquiv_apply (p : T ⟶ space X ι) (i : ι) :
    ((homEquiv T X ι p).val i).val = prod.lift (𝟙 T) (p ≫ eval X ι i) := rfl

theorem tupleEquiv_natural (p : T ⟶ space X ι) (f : U ⟶ T) :
    tupleEquiv U X ι (f ≫ p) = pullTuple f (tupleEquiv T X ι p) :=
  Subtype.ext (funext fun _ => Category.assoc _ _ _)

theorem homEquiv_natural (p : T ⟶ space X ι) (f : U ⟶ T) :
    homEquiv U X ι (f ≫ p) = pullSections f (homEquiv T X ι p) := by
  change sectionsEquiv U X ι (tupleEquiv U X ι (f ≫ p)) =
    sectionsEquiv U X ι (pullTuple f ((sectionsEquiv T X ι).symm
      (sectionsEquiv T X ι (tupleEquiv T X ι p))))
  rw [Equiv.symm_apply_apply, tupleEquiv_natural]

variable (X) {κ : Type w} [Finite κ]

/-- Keep an ordered subconfiguration. This includes permutations of the labels. -/
def restrict (e : κ ↪ ι) : space X ι ⟶ space X κ :=
  lift ⟨fun i => 𝟙 _ ≫ eval X ι (e i),
    fun _ _ h => eval_apart (𝟙 (space X ι)) (e.injective.ne h)⟩

theorem restrict_eval (e : κ ↪ ι) (i : κ) : restrict X e ≫ eval X κ i = eval X ι (e i) := by
  rw [restrict, lift_eval]
  exact Category.id_comp _

theorem restrict_refl : restrict X (Function.Embedding.refl ι) = 𝟙 (space X ι) := by
  apply hom_ext
  intro i
  rw [restrict_eval, Category.id_comp]
  rfl

theorem restrict_trans {τ : Type*} [Finite τ] (e : τ ↪ κ) (f : κ ↪ ι) :
    restrict X (e.trans f) = restrict X f ≫ restrict X e := by
  apply hom_ext
  intro i
  rw [restrict_eval, Category.assoc, restrict_eval, restrict_eval]
  rfl

end Nyll.ModuliOfCurves.Configuration
