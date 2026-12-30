/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Valuation.RamificationGroup

/-! # Reduction of a stabilizer over a trivially valued subfield -/

@[expose] public section

universe u v

open IsLocalRing

namespace ValuationSubring

variable (k : Type u) {E : Type v} [Field k] [Field E] [Algebra k E]
    (V : ValuationSubring E) [Algebra k V] [IsScalarTower k V E]

/-- An automorphism preserving a valuation ring containing the base field
acts on its residue field by a base-preserving automorphism. -/
noncomputable def residueActionOverBase :
    V.decompositionSubgroup k →* (ResidueField V ≃ₐ[k] ResidueField V) where
  toFun g := AlgEquiv.ofCommutes (e := MulSemiringAction.toRingEquiv _ _ g) (by
    intro c
    change residue V (g • algebraMap k V c) = residue V (algebraMap k V c)
    refine congrArg (residue V) (Subtype.ext ?_)
    change g.val (algebraMap V E (algebraMap k V c)) = algebraMap V E (algebraMap k V c)
    rw [← IsScalarTower.algebraMap_apply k V E, g.val.commutes])
  map_one' := AlgEquiv.ext fun x ↦ one_smul (V.decompositionSubgroup k) x
  map_mul' g h := AlgEquiv.ext fun x ↦ mul_smul g h x

/-- Reduction commutes with the induced action on the residue field. -/
theorem residueActionOverBase_apply (g : V.decompositionSubgroup k) (x : V) :
    residueActionOverBase k V g (residue V x) = residue V (g • x) := rfl

end ValuationSubring
