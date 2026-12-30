/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.CompatibleAdditive

/-! # Extension of the additive isometries to the full closure -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

open GaloisLevel

variable {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra L B]
    [IsSepClosure K A] [IsSepClosure L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {D : FiniteGaloisIntermediateField K A} {C : FiniteGaloisIntermediateField L B}

open Filter IntermediateField
open scoped Topology

/-- Agreement with an additive isometry on every matched pair. -/
def IsAdditiveOnLevels (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (f : B → A) : Prop :=
  ∀ {D : FiniteGaloisIntermediateField K A} {C : FiniteGaloisIntermediateField L B}
    (m : Matches φ D C), ∃ e : AdditiveAt m, ∀ x : C, f x = (e.iso x : A)

private theorem pair_level (L : Type*) [Field L] [Algebra L B] [IsGalois L B] (x y : B) :
    ∃ F : FiniteGaloisIntermediateField L B, x ∈ F.toIntermediateField ∧
      y ∈ F.toIntermediateField :=
  ⟨FiniteGaloisIntermediateField.adjoin L {x, y},
    Set.pair_subset_iff.mp (FiniteGaloisIntermediateField.subset_adjoin L {x, y})⟩

/-- A single function on the full closure inducing the chosen additive
isometries on every matched pair. -/
theorem FiniteUpper.common_function (h : FiniteUpper φ) :
    ∃ f : B → A, IsAdditiveOnLevels φ f := by
  obtain ⟨e, he⟩ := h.compatible_additive
  choose F hF _ using fun x : B ↦ pair_level L x x
  choose E m using fun x : B ↦ exists_match φ.symm (F x)
  let f (x : B) := (e (E x) (F x) (m x).symm).iso ⟨x, hF x⟩
  refine ⟨fun x ↦ (f x : A), fun {D C} r ↦ ⟨e D C r, ?_⟩⟩
  exact fun x ↦ he _ _ _ _ _ _ ⟨x, hF x⟩ x rfl


namespace IsAdditiveOnLevels

variable {f : B → A} (hf : IsAdditiveOnLevels φ f)

include hf in
/-- Choose one pair of levels containing both arguments. -/
theorem pair (x y : B) : ∃ (D : FiniteGaloisIntermediateField K A)
    (C : FiniteGaloisIntermediateField L B) (m : Matches φ D C) (e : AdditiveAt m),
    x ∈ C.toIntermediateField ∧ y ∈ C.toIntermediateField ∧
      ∀ z : C, f z = (e.iso z : A) := by
  obtain ⟨C, hx, hy⟩ := pair_level L x y
  obtain ⟨D, r⟩ := exists_match φ.symm C
  obtain ⟨e, he⟩ := hf r.symm
  exact ⟨D, C, r.symm, e, hx, hy, he⟩

include hf in
/-- The level bijections supply global injectivity and surjectivity. -/
theorem bijective : Function.Bijective f := by
  constructor
  · intro x y hxy
    obtain ⟨_, C, _, e, hx, hy, he⟩ := hf.pair x y
    have h : e.iso ⟨x, hx⟩ = e.iso ⟨y, hy⟩ := Subtype.ext
      ((he ⟨x, hx⟩).symm.trans (hxy.trans (he ⟨y, hy⟩)))
    exact congrArg (fun z : C ↦ (z : B)) (e.iso.injective h)
  intro a
  obtain ⟨D, ha, -⟩ := pair_level K a a
  obtain ⟨C, m⟩ := exists_match φ D
  obtain ⟨e, he⟩ := hf m
  obtain ⟨x, hx⟩ := e.iso.surjective ⟨a, ha⟩
  exact ⟨x, (he x).trans (congrArg Subtype.val hx)⟩

include hf in
/-- Evaluate the sum inside one matched pair. -/
theorem add (x y : B) : f (x + y) = f x + f y := by
  obtain ⟨_, _, _, e, hx, hy, he⟩ := hf.pair x y
  exact (he (⟨x, hx⟩ + ⟨y, hy⟩)).trans (by
    rw [map_add, IntermediateField.coe_add, ← he, ← he])

include hf in
/-- The normalization at one survives extension. -/
theorem one : f 1 = 1 := by
  obtain ⟨_, _, _, e, _, _, he⟩ := hf.pair 1 1
  exact (he 1).trans (congrArg Subtype.val e.one)

include hf in
/-- The finite actions give the original equivariance equation. -/
theorem action (g : Gal(A/K)) (x : B) : f (φ g x) = g (f x) := by
  obtain ⟨D, C, m, e, hx, -, he⟩ := hf.pair x x
  let z : C := ⟨x, hx⟩
  change f (φ g z) = g (f z)
  rw [← m.equiv_apply g z, he, he, e.apply]

end IsAdditiveOnLevels

end Nyll.NeukirchUchida.Local
