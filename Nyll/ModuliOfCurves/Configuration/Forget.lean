/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Configuration.Space

/-!
# Forgetting a point

The configuration with one extra label is the complement of the universal
sections in the pullback of the given family. The isomorphism respects the
projection to the old configuration and the evaluation of the new label.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Configuration

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

variable {S : Scheme.{u}} {X T : Over S}

/-- The graph is the equalizer of the tautological point and the given one. -/
theorem range_graph (f : T ⟶ X) :
    Set.range (graphEquiv T X f).val.left =
      Set.range (equalizer.ι ((prod.fst : T ⨯ X ⟶ T) ≫ f) prod.snd).left := by
  let g := (graphEquiv T X f).val
  let e := equalizer.ι ((prod.fst : T ⨯ X ⟶ T) ≫ f) prod.snd
  have hg : g ≫ prod.fst ≫ f = g ≫ prod.snd := by
    change prod.lift (𝟙 T) f ≫ prod.fst ≫ f = prod.lift (𝟙 T) f ≫ prod.snd
    rw [← Category.assoc, prod.lift_fst, prod.lift_snd, Category.id_comp]
  have he : (e ≫ prod.fst) ≫ g = e := by
    change (e ≫ prod.fst) ≫ prod.lift (𝟙 T) f = e
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, Category.comp_id]
    · rw [Category.assoc, prod.lift_snd, Category.assoc]
      exact equalizer.condition _ _
  change Set.range g.left = Set.range e.left
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    refine ⟨(equalizer.lift g hg).left z, ?_⟩
    exact congrArg (fun k : T ⟶ T ⨯ X => k.left z) (equalizer.lift_ι g hg)
  · rintro _ ⟨z, rfl⟩
    refine ⟨(e ≫ prod.fst).left z, ?_⟩
    exact congrArg (fun k => k.left z) he

variable [IsSeparated X.hom] {ι : Type v} [Finite ι]

/-- Add a disjoint relative point, using `none` for its new label. -/
def insert (p : T ⟶ space X ι) (q : T ⟶ X) (h : ∀ i, Apart (p ≫ eval X ι i) q) :
    T ⟶ space X (Option ι) :=
  lift ⟨fun j => j.elim q (fun i => p ≫ eval X ι i), by
    rintro (_ | i) (_ | j) hne
    · exact (hne rfl).elim
    · exact (h j).symm
    · exact h i
    · exact eval_apart p (fun e => hne (congrArg some e))⟩

theorem insert_none (p : T ⟶ space X ι) (q : T ⟶ X) (h : ∀ i, Apart (p ≫ eval X ι i) q) :
    insert p q h ≫ eval X (Option ι) none = q := by
  rw [insert, lift_eval]
  rfl

theorem insert_some (p : T ⟶ space X ι) (q : T ⟶ X) (h : ∀ i, Apart (p ≫ eval X ι i) q) (i : ι) :
    insert p q h ≫ eval X (Option ι) (some i) = p ≫ eval X ι i := by
  rw [insert, lift_eval]
  rfl

theorem insert_restrict (p : T ⟶ space X ι) (q : T ⟶ X) (h : ∀ i, Apart (p ≫ eval X ι i) q) :
    insert p q h ≫ restrict X Function.Embedding.some = p := by
  apply hom_ext
  intro i
  rw [Category.assoc, restrict_eval]
  exact insert_some p q h i

variable (X ι)

/-- The open where the new point avoids all the universal sections. -/
def universalOpen : (space X ι ⨯ X).left.Opens :=
  away (fun i : ι => (prod.fst : space X ι ⨯ X ⟶ space X ι) ≫ eval X ι i)
    (fun _ => prod.snd)

theorem mem_universalOpen_iff (z : (space X ι ⨯ X).left) :
    z ∈ universalOpen X ι ↔
      ∀ i, z ∉ Set.range (graphEquiv (space X ι) X (eval X ι i)).val.left := by
  simp only [range_graph]
  exact Set.mem_iInter

/-- The family pulled back to the configuration scheme, with all tautological sections removed. -/
abbrev punctured : Over S := openPart (space X ι ⨯ X) (universalOpen X ι)

/-- Record the old configuration and the extra point separately. -/
def forgetPair : space X (Option ι) ⟶ space X ι ⨯ X :=
  prod.lift (restrict X Function.Embedding.some) (eval X (Option ι) none)

theorem forgetPair_fst : forgetPair X ι ≫ prod.fst = restrict X Function.Embedding.some :=
  prod.lift_fst _ _

theorem forgetPair_snd : forgetPair X ι ≫ prod.snd = eval X (Option ι) none :=
  prod.lift_snd _ _

theorem range_forgetPair : Set.range (forgetPair X ι).left ⊆ universalOpen X ι := by
  apply (range_subset_away_iff _ _ _).mpr
  intro i
  rw [← Category.assoc, forgetPair_fst, restrict_eval, forgetPair_snd]
  have h := eval_apart (𝟙 (space X (Option ι))) (show some i ≠ none by intro e; cases e)
  simp only [Category.id_comp] at h
  exact h

variable {X ι}

/-- Assemble an old configuration and a point lying off its sections. -/
def assemble (u : T ⟶ space X ι ⨯ X) (hu : Set.range u.left ⊆ universalOpen X ι) :
    T ⟶ space X (Option ι) :=
  insert (u ≫ prod.fst) (u ≫ prod.snd) (by
    intro i
    rw [Category.assoc]
    exact (range_subset_away_iff _ _ u).mp hu i)

theorem assemble_forgetPair (u : T ⟶ space X ι ⨯ X) (hu : Set.range u.left ⊆ universalOpen X ι) :
    assemble u hu ≫ forgetPair X ι = u := by
  apply prod.hom_ext
  · rw [Category.assoc, forgetPair_fst, assemble, insert_restrict]
  · rw [Category.assoc, forgetPair_snd, assemble, insert_none]

instance : Mono (forgetPair X ι) where
  right_cancellation {Z} p q e := by
    apply hom_ext
    rintro (_ | i)
    · have h := congrArg (fun k : Z ⟶ space X ι ⨯ X => k ≫ prod.snd) e
      simpa only [Category.assoc, forgetPair_snd] using h
    · have h := congrArg (fun k : Z ⟶ space X ι ⨯ X => k ≫ prod.fst ≫ eval X ι i) e
      simp only [← Category.assoc] at h
      rw [Category.assoc p, Category.assoc q, forgetPair_fst, Category.assoc,
        Category.assoc, restrict_eval] at h
      exact h

variable (X ι)

/-- Forgetting one ordered point is the punctured universal family. -/
def addPointIso : space X (Option ι) ≅ punctured X ι where
  hom := openLift _ (forgetPair X ι) (range_forgetPair X ι)
  inv := assemble (inclusion (universalOpen X ι))
    (by change Set.range (universalOpen X ι).ι ⊆ _; rw [Scheme.Opens.range_ι])
  hom_inv_id := by
    apply (cancel_mono (forgetPair X ι)).mp
    rw [Category.assoc, assemble_forgetPair, openLift_inclusion, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (inclusion (universalOpen X ι))).mp
    rw [Category.assoc, openLift_inclusion, assemble_forgetPair, Category.id_comp]

theorem addPointIso_inclusion :
    (addPointIso X ι).hom ≫ inclusion (universalOpen X ι) = forgetPair X ι :=
  openLift_inclusion _ _ (range_forgetPair X ι)

theorem addPointIso_forget :
    (addPointIso X ι).hom ≫ inclusion (universalOpen X ι) ≫ prod.fst =
      restrict X Function.Embedding.some := by
  rw [← Category.assoc, addPointIso_inclusion, forgetPair_fst]

theorem addPointIso_eval :
    (addPointIso X ι).hom ≫ inclusion (universalOpen X ι) ≫ prod.snd =
      eval X (Option ι) none := by
  rw [← Category.assoc, addPointIso_inclusion, forgetPair_snd]

instance : IsOpenImmersion (forgetPair X ι).left := by
  have : IsIso (addPointIso X ι).hom.left :=
    inferInstanceAs (IsIso ((Over.forget S).map (addPointIso X ι).hom))
  rw [← addPointIso_inclusion, Over.comp_left]
  infer_instance

end Nyll.ModuliOfCurves.Configuration
