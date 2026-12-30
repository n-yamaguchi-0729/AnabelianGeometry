/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Configuration.Fiber
public import Nyll.ModuliOfCurves.GenusZero.Punctures

/-!
# The projective line with rational punctures as a forgetful fiber

The classifying point comes from the actual sections of Proj. The resulting
pullback square identifies the punctured open used in the fundamental group
calculation with the fiber of the configuration scheme, before passage to
any projective quotient.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.GenusZero

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open Nyll.ModuliOfCurves.Configuration

universe u v

variable {K : Type u} [Field K] {ι : Type v}

/-- The projective line considered over its coefficient field. -/
abbrev line (K : Type u) [Field K] : Over (Spec (.of K)) := Over.mk (π K 1)

instance line_separated : IsSeparated (line K).hom := inferInstanceAs (IsSeparated (π K 1))

/-- The section determined by a projective point. -/
def pointSection (p : Projectivization K (K × K)) : Over.mk (𝟙 _) ⟶ line K :=
  Over.homMk (rationalPunctureSection p.rep p.rep_ne_zero)
    (rationalPunctureSection_comp_π p.rep p.rep_ne_zero)

theorem mem_pointSection_range (p : Projectivization K (K × K)) (z : (line K).left) :
    z ∈ Set.range (pointSection p).left ↔ z = projectiveRationalPoint p := by
  constructor
  · rintro ⟨w, rfl⟩
    have hw : w = coefficientFieldPoint (K := K) :=
      @Subsingleton.elim ↥(Spec (.of K)) _ w _
    rw [hw]
    rfl
  · intro h
    exact ⟨coefficientFieldPoint, h.symm⟩

theorem pointSection_apart {p q : Projectivization K (K × K)} (hpq : p ≠ q) :
    Apart (pointSection p) (pointSection q) := by
  have h : Disjoint (Set.range (pointSection p).left) (Set.range (pointSection q).left) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact projectiveRationalPoint_injective.ne hpq
      (((mem_pointSection_range p z).mp hz).symm.trans ((mem_pointSection_range q z).mp hz'))
  exact fun W hw a => (disjoint_ranges_iff _ _).mp h W hw a a

variable [Fintype ι] (x : Marking K ι)

/-- The configuration as a rational point of the relative configuration scheme. -/
def classifyingPoint : Over.mk (𝟙 _) ⟶ space (line K) (Fin 3 ⊕ ι) :=
  Configuration.lift ⟨fun i => pointSection (x i),
    fun _ _ h => pointSection_apart (x.injective.ne h)⟩

theorem classifyingPoint_eval (i : Fin 3 ⊕ ι) :
    classifyingPoint x ≫ eval (line K) (Fin 3 ⊕ ι) i = pointSection (x i) := by
  rw [classifyingPoint, lift_eval]

theorem complement_sections (z : (line K).left) :
    z ∈ rationalConfigurationOpen (boundary x) ↔
      ∀ i, z ∉ Set.range (classifyingPoint x ≫ eval (line K) (Fin 3 ⊕ ι) i).left := by
  refine (mem_complement_iff x z).trans (forall_congr' fun i => ?_)
  rw [classifyingPoint_eval]
  exact not_congr (mem_pointSection_range (x i) z).symm

/-- The actual punctured Proj scheme is a pullback of the map forgetting the new point. -/
theorem puncturedLine_isPullback :
    IsPullback
      (Over.mkIdTerminal.from (openPart (line K) (rationalConfigurationOpen (boundary x))))
      (fiberMap (classifyingPoint x) _ (complement_sections x)) (classifyingPoint x)
      (Configuration.restrict (line K) Function.Embedding.some) :=
  fiber_isPullback (classifyingPoint x) _ (complement_sections x)

end Nyll.ModuliOfCurves.GenusZero
