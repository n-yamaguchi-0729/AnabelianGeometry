/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Filter.Finite
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelExceptionalFamily

/-! # Projection from a nongeneric locus with finite fibres -/

@[expose] public section

namespace AlgebraicCurve.Constructible.CurveParameter

open Filter

universe u

variable {K X Y : Type u} [Field K] (c : CurveParameter K X) (d : CurveParameter K Y)
  {m n : ℕ}

/-- Constructibility after arbitrary simultaneous substitutions for both tuples. -/
def relationWith (r : (Fin m → X) → (Fin n → Y) → Prop) : Prop :=
  ∀ {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
    (P : I → Fin m → X) (Q : I → Fin n → Y),
    c.variesTuple x P → d.variesTuple x Q → Family x (fun i => r (P i) (Q i))

/-- The two tuples may be coordinates on the same curve. -/
abbrev relation (r : (Fin m → X) → (Fin n → X) → Prop) : Prop :=
  c.relationWith c r

theorem insert {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
    {P : I → Fin m → X} {t : I → X} (hP : c.variesTuple x P) (ht : c.varies x t)
    (j : Fin (m + 1)) :
    c.variesTuple x (fun i => Fin.insertNth j (t i) (P i)) := by
  intro i
  induction i using j.succAboveCases
  · simpa only [Fin.insertNth_apply_same] using ht
  · rename_i k
    simpa only [Fin.insertNth_apply_succAbove] using hP k

variable {r : (Fin (m + 1) → X) → (Fin n → Y) → Prop}

/-- Retain the projection deleting the indicated coordinate on its exceptional locus. -/
def thinProjection (r : (Fin (m + 1) → X) → (Fin n → Y) → Prop) (j : Fin (m + 1))
    (P : Fin m → X) (Q : Fin n → Y) : Prop :=
  ∃ a : X, ExceptionalCoordinate (fun x => ∃ y, r x y) (Fin.insertNth j a P) j ∧
    r (Fin.insertNth j a P) Q

theorem relation_thinProjection (hr : c.relationWith d r) (j : Fin (m + 1)) :
    c.relationWith d (thinProjection r j) := by
  intro I A _ _ x P Q hP hQ
  refine c.project (p := fun i a =>
    ExceptionalCoordinate (fun z => ∃ y, r z y) (Fin.insertNth j a (P i)) j ∧
      r (Fin.insertNth j a (P i)) (Q i)) ?_
  intro J B _ _ y v t hv ht
  have hZ := c.insert (c.substTuple hP hv) ht j
  refine Family.inter (c.exceptionalCoordinate (p := fun _ z => ∃ y, r z y) hZ j ?_)
    (hr _ _ hZ (d.substTuple hQ hv))
  intro V D _ _ z w Z hw hZ'
  refine d.projectTuple (p := fun i T => r (Z i) T) ?_
  intro U E _ _ a u T hu hY
  exact hr _ _ (c.substTuple hZ' hu) hY

theorem finite_thinProjection (hf : ∀ P, {Q | r P Q}.Finite)
    (hn : ∀ᶠ P in tupleCofinite (m + 1), ¬∃ Q, r P Q)
    (j : Fin (m + 1)) (P : Fin m → X) :
    {Q | thinProjection r j P Q}.Finite := by
  have hs := finite_succAbove_exceptionalCoordinate
    (p := fun z => ∃ Q, r z Q) hn j P
  refine (hs.biUnion (t := fun z => {Q | r z Q}) (fun z _ => hf z)).subset ?_
  rintro Q ⟨a, ha, hr⟩
  refine Set.mem_biUnion (x := Fin.insertNth j a P) ?_ hr
  exact ⟨ha, Fin.insertNth_comp_succAbove j a P⟩

/-- A finite choice of projections lowers the source dimension by one. -/
theorem avoid_thin_projection (hr : c.relationWith d r) (hf : ∀ P, {Q | r P Q}.Finite)
    (hn : ∀ᶠ P in tupleCofinite (m + 1), ¬∃ Q, r P Q)
    (ih : ∀ s : (Fin m → X) → (Fin n → Y) → Prop, c.relationWith d s →
      (∀ P, {Q | s P Q}.Finite) → ∀ᶠ Q in tupleCofinite n, ¬∃ P, s P Q) :
    ∀ᶠ Q in tupleCofinite n, ¬∃ P, r P Q := by
  have hh : ∀ᶠ Q in tupleCofinite n, ∀ j, ¬∃ P, thinProjection r j P Q :=
    eventually_all.mpr fun j =>
      ih _ (c.relation_thinProjection d hr j) (finite_thinProjection hf hn j)
  refine hh.mono ?_
  rintro Q hQ ⟨P, hP⟩
  obtain ⟨j, hj⟩ := exists_exceptionalCoordinate
    (p := fun z => ∃ y, r z y) hn (t := P) ⟨Q, hP⟩
  refine hQ j ⟨P ∘ j.succAbove, P j, ?_⟩
  have he : Fin.insertNth j (P j) (P ∘ j.succAbove) = P :=
    Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
  rw [he]
  exact ⟨hj, hP⟩

end AlgebraicCurve.Constructible.CurveParameter
