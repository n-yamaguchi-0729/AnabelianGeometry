/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Configuration.Forget

/-!
# The fiber of a forgetful map over a fixed configuration

Given sections of a separated family over its base, the open complement of
their images is a pullback of the forgetful map. The complement is specified
by its underlying open set, so the result also applies when the family and
its punctured open have already been constructed independently.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Configuration

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

variable {S : Scheme.{u}} {X T : Over S} [IsSeparated X.hom] {ι : Type v} [Finite ι]

theorem hom_ext_option {f g : T ⟶ space X (Option ι)}
    (h : f ≫ restrict X Function.Embedding.some = g ≫ restrict X Function.Embedding.some)
    (k : f ≫ eval X (Option ι) none = g ≫ eval X (Option ι) none) : f = g := by
  apply (cancel_mono (forgetPair X ι)).mp
  apply prod.hom_ext
  · rw [Category.assoc, Category.assoc, forgetPair_fst]
    exact h
  · rw [Category.assoc, Category.assoc, forgetPair_snd]
    exact k

theorem old_apart_new (f : T ⟶ space X (Option ι)) (i : ι) :
    Apart ((f ≫ restrict X Function.Embedding.some) ≫ eval X ι i)
      (f ≫ eval X (Option ι) none) := by
  rw [Category.assoc, restrict_eval]
  exact eval_apart f (show some i ≠ none by intro e; cases e)

variable (p : Over.mk (𝟙 S) ⟶ space X ι) (V : X.left.Opens)
  (hV : ∀ z, z ∈ V ↔ ∀ i, z ∉ Set.range (p ≫ eval X ι i).left)

include hV in
theorem range_subset_complement_iff (a : T ⟶ Over.mk (𝟙 S)) (q : T ⟶ X) :
    Set.range q.left ⊆ V ↔ ∀ i, Apart ((a ≫ p) ≫ eval X ι i) q := by
  constructor
  · intro h i W hw b
    have hd : Disjoint (Set.range (p ≫ eval X ι i).left) (Set.range q.left) := by
      rw [Set.disjoint_left]
      exact fun z hz ht => (hV z).mp (h ht) i hz
    rw [Category.assoc, ← Category.assoc b]
    exact (disjoint_ranges_iff _ _).mp hd W hw (b ≫ a) b
  · intro h z hz
    apply (hV z).mpr
    intro i
    have hd : Disjoint (Set.range (p ≫ eval X ι i).left) (Set.range q.left) := by
      rw [disjoint_ranges_iff]
      intro W hw x b
      rw [Over.mkIdTerminal.hom_ext x (b ≫ a), Category.assoc, ← Category.assoc a]
      exact h i W hw b
    exact fun hm => Set.disjoint_left.mp hd hm hz

/-- Add the point of the given complement to the fixed configuration. -/
def fiberMap : openPart X V ⟶ space X (Option ι) :=
  insert (Over.mkIdTerminal.from _ ≫ p) (inclusion V)
    ((range_subset_complement_iff p V hV _ _).mp (by
      change Set.range V.ι ⊆ _
      rw [Scheme.Opens.range_ι]))

theorem fiberMap_forget :
    fiberMap p V hV ≫ restrict X Function.Embedding.some = Over.mkIdTerminal.from _ ≫ p := by
  rw [fiberMap, insert_restrict]

theorem fiberMap_eval : fiberMap p V hV ≫ eval X (Option ι) none = inclusion V := by
  rw [fiberMap, insert_none]

/-- The complement of the fixed sections is the actual pullback in the slice. -/
theorem fiber_isPullback :
    IsPullback (Over.mkIdTerminal.from (openPart X V)) (fiberMap p V hV) p
      (restrict X Function.Embedding.some) := by
  let r := restrict X (Function.Embedding.some (α := ι))
  let q := eval X (Option ι) none
  have hr (s : PullbackCone p r) : Set.range (s.snd ≫ q).left ⊆ V := by
    apply (range_subset_complement_iff p V hV s.fst _).mpr
    intro i
    rw [s.condition]
    exact old_apart_new s.snd i
  let l (s : PullbackCone p r) := openLift V (s.snd ≫ q) (hr s)
  have hl (s : PullbackCone p r) : l s ≫ inclusion V = s.snd ≫ q :=
    openLift_inclusion V _ (hr s)
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (f := p) (g := r)
    (fst := Over.mkIdTerminal.from (openPart X V)) (snd := fiberMap p V hV)
    (fiberMap_forget p V hV).symm l (fun _ => Over.mkIdTerminal.hom_ext _ _) ?_ ?_)
  · intro s
    apply hom_ext_option
    · rw [Category.assoc, fiberMap_forget, ← Category.assoc,
        Over.mkIdTerminal.hom_ext (l s ≫ Over.mkIdTerminal.from _) s.fst]
      exact s.condition
    · rw [Category.assoc, fiberMap_eval]
      exact hl s
  · intro s m _ hm
    apply (cancel_mono (inclusion V)).mp
    rw [hl, ← hm, Category.assoc]
    exact congrArg (fun k => m ≫ k) (fiberMap_eval p V hV).symm

end Nyll.ModuliOfCurves.Configuration
