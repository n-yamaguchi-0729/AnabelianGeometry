/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Models.Construction.Basic

/-! # Places meeting an open through their centres -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicCurve

variable {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (.of K)) [IsIntegral C]

/-- No separatedness is assumed, so the centre locus need not be a singleton. -/
noncomputable def placeCentres :
    let _ := (baseToFunctionField c).toAlgebra
    Place K C.functionField → Set C :=
  let _ := (baseToFunctionField c).toAlgebra
  fun v => {x | IsClosed ({x} : Set C) ∧
    (algebraMap (C.presheaf.stalk x) C.functionField).range = v.toValuationSubring.toSubring}

/-- Places associated with points of the given set. -/
noncomputable def placesOf (U : C.Opens) :
    let _ := (baseToFunctionField c).toAlgebra
    Set (Place K C.functionField) :=
  let _ := (baseToFunctionField c).toAlgebra
  {v | ((U : Set C) ∩ placeCentres c v).Nonempty}

theorem mem_placesOf_iff (U : C.Opens) :
    let _ := (baseToFunctionField c).toAlgebra
    ∀ v : Place K C.functionField, v ∈ placesOf c U ↔ ∃ x : C, x ∈ U ∧ IsClosed ({x} : Set C) ∧
      (algebraMap (C.presheaf.stalk x) C.functionField).range = v.toValuationSubring.toSubring :=
  fun _ => Iff.rfl

theorem placesOf_subset_iff (U : C.Opens) :
    let _ := (baseToFunctionField c).toAlgebra
    ∀ T : Set (Place K C.functionField), placesOf c U ⊆ T ↔
      ∀ x ∈ U, ∀ v, x ∈ placeCentres c v → v ∈ T := by
  intro alg T
  constructor
  · exact fun h x hx _ hv => h ⟨x, hx, hv⟩
  · rintro h v ⟨x, hx, hv⟩
    exact h x hx v hv

theorem placesOf_mono {U V : C.Opens} (h : U ≤ V) :
    let _ := (baseToFunctionField c).toAlgebra
    placesOf c U ⊆ placesOf c V := by
  intro alg
  exact (placesOf_subset_iff c U _).mpr fun x hx _ hv => ⟨x, h hx, hv⟩

theorem placesOf_sup (U V : C.Opens) :
    let _ := (baseToFunctionField c).toAlgebra
    placesOf c (U ⊔ V) = placesOf c U ∪ placesOf c V := by
  intro alg
  refine Set.Subset.antisymm ((placesOf_subset_iff c _ _).mpr ?_)
    (Set.union_subset (placesOf_mono c le_sup_left) (placesOf_mono c le_sup_right))
  intro x hx v hv
  exact Or.imp (fun h => ⟨x, h, hv⟩) (fun h => ⟨x, h, hv⟩)
    (show x ∈ U ∨ x ∈ V from hx)

theorem placesOf_bot :
    let _ := (baseToFunctionField c).toAlgebra
    placesOf c (⊥ : C.Opens) = ∅ := by
  intro alg
  exact Set.Subset.antisymm ((placesOf_subset_iff c _ _).mpr fun _ h => False.elim h)
    (Set.empty_subset _)

end AlgebraicCurve
