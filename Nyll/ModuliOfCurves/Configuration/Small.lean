/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Configuration.Space

/-!
# Relative configurations with at most one label

Empty configurations recover the base and a single label recovers the
family. Both isomorphisms live over the original base.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Configuration

open CategoryTheory AlgebraicGeometry

universe u v

variable {S : Scheme.{u}} (X : Over S) [IsSeparated X.hom] (ι : Type v)

/-- With no labels, the only configuration is the empty one. -/
def emptyIso [IsEmpty ι] : space X ι ≅ Over.mk (𝟙 S) where
  hom := Over.mkIdTerminal.from _
  inv := lift ⟨isEmptyElim, fun i => isEmptyElim i⟩
  hom_inv_id := hom_ext fun i => isEmptyElim i
  inv_hom_id := Over.mkIdTerminal.hom_ext _ _

/-- A one-point configuration is recovered by evaluation at its only label. -/
def singleIso [Unique ι] : space X ι ≅ X where
  hom := eval X ι default
  inv := lift ⟨fun _ => 𝟙 X, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  hom_inv_id := by
    apply hom_ext
    intro i
    rw [Category.assoc, lift_eval, Category.id_comp, Subsingleton.elim i default]
    exact Category.comp_id _
  inv_hom_id := lift_eval _ _

end Nyll.ModuliOfCurves.Configuration
