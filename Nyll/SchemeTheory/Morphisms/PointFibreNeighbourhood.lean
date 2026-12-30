/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # Finite neighbourhoods of finite fibres on rational points -/

@[expose] public section

open CategoryTheory NeronModelInfra

namespace AlgebraicGeometry.PointFibre

universe u

variable {X Y : Scheme.{u}} {K : Type u} [Field K]
  (s : X ⟶ Spec (CommRingCat.of K)) {t : Y ⟶ Spec (CommRingCat.of K)}
  (f : X ⟶ Y)

/-- The fibre of a scheme map on rational points. -/
abbrev Points (y : SchemeHomOver (𝟙 _) t) :=
  {x : SchemeHomOver (𝟙 _) s // x.val ≫ f = y.val}

variable [IsAlgClosed K] [LocallyOfFiniteType s] [LocallyOfFiniteType t]
  (hf : f ≫ t = s) (y : SchemeHomOver (𝟙 _) t)

include hf in
/-- A finite fibre of rational points accounts for all underlying points of the fibre:
closed points are dense and each rational point is closed. -/
theorem finite_preimage [Finite (Points s f y)] :
    (f ⁻¹' {y.val (IsLocalRing.closedPoint K)}).Finite := by
  let Z := f ⁻¹' {y.val (IsLocalRing.closedPoint K)}
  have hc : IsClosed Z := ((pointEquivClosedPoint t y).property).preimage f.continuous
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  let g (x : Points s f y) := x.val.val (IsLocalRing.closedPoint K)
  have hh : Z ∩ closedPoints X ⊆ Set.range g := by
    rintro a ⟨ha, hclosed⟩
    let x : SchemeHomOver (𝟙 _) s :=
      ⟨pointOfClosedPoint s a hclosed, pointOfClosedPoint_comp s a hclosed⟩
    have he : x.val (IsLocalRing.closedPoint K) = a := pointOfClosedPoint_apply s a _ _
    have hy : x.val ≫ f = y.val := by
      refine ext_of_apply_closedPoint_eq t ?_ y.property ?_
      · rw [Category.assoc, hf, x.property]
      · change f (x.val (IsLocalRing.closedPoint K)) = _
        rw [he]
        exact ha
    exact ⟨⟨x, hy⟩, he⟩
  have hfin := (Set.finite_range g).subset hh
  have hcl : IsClosed (Z ∩ closedPoints X) := by
    rw [← Set.biUnion_of_singleton (Z ∩ closedPoints X)]
    exact hfin.isClosed_biUnion fun _ h => mem_closedPoints_iff.mp h.2
  have he := JacobsonSpace.closure_inter_closedPoints_eq_closure hc.isLocallyClosed
  rw [hcl.closure_eq, hc.closure_eq] at he
  rwa [he] at hfin

include hf in
/-- Properness makes the map finite on a neighbourhood of such a point. -/
theorem exists_finite_neighbourhood [IsProper f] [Finite (Points s f y)] :
    ∃ U : Y.Opens, y.val (IsLocalRing.closedPoint K) ∈ U ∧ IsFinite (f ∣_ U) :=
  exists_isFinite_morphismRestrict_of_finite_preimage_singleton f _ (finite_preimage s f hf y)

end AlgebraicGeometry.PointFibre
