/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Configuration.Space
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Distinct relative points of the affine line

Two coordinates on a test scheme give disjoint sections if and only if
their difference is a global unit. Testing at the spectra of residue fields
proves the converse even on nonreduced, nonaffine test schemes.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.GenusZero

open CategoryTheory AlgebraicGeometry Configuration

universe u

section Units

variable {X Y : Scheme.{u}}

/-- A global section is invertible exactly when its basic open is all of the scheme. -/
theorem isUnit_iff_basicOpen_top (a : Γ(X, ⊤)) : IsUnit a ↔ X.basicOpen a = ⊤ := by
  refine ⟨fun h => X.basicOpen_of_isUnit h, fun h => ?_⟩
  apply X.toRingedSpace.isUnit_of_isUnit_germ
  intro x hx
  exact (X.mem_basicOpen_top a x).mp (by rw [h]; exact hx)

theorem range_subset_basicOpen_iff (f : Y ⟶ X) (a : Γ(X, ⊤)) :
    Set.range f ⊆ X.basicOpen a ↔ IsUnit (f.appTop a) := by
  rw [isUnit_iff_basicOpen_top, ← Scheme.preimage_basicOpen_top]
  constructor
  · intro h
    exact top_unique fun x _ => f.mem_preimage.mpr (h ⟨x, rfl⟩)
  · rintro h _ ⟨y, rfl⟩
    exact f.mem_preimage.mp (by rw [h]; trivial)

/-- Nonvanishing after all nonempty tests is stronger than being a nonzero section. -/
theorem isUnit_iff_all_tests (a : Γ(X, ⊤)) :
    IsUnit a ↔ ∀ (W : Scheme.{u}), Nonempty W → ∀ f : W ⟶ X, f.appTop a ≠ 0 := by
  constructor
  · rintro h W ⟨w⟩ f he
    have hu := (h.map f.appTop.hom).map (W.Γevaluation w).hom
    exact hu.ne_zero (by rw [he, map_zero])
  · intro h
    rw [isUnit_iff_basicOpen_top]
    apply top_unique
    intro x _
    let W := Spec (X.residueField x)
    let f := X.fromSpecResidueField x
    obtain ⟨w⟩ : Nonempty W := inferInstanceAs (Nonempty ↥(Spec (X.residueField x)))
    have hi : Function.Injective (W.Γevaluation w) :=
      (ConcreteCategory.bijective_of_isIso ((Spec (.of (X.residueField x))).Γevaluation w)).1
    have hn : X.Γevaluation (f w) a ≠ 0 := by
      intro hz
      apply h W ⟨w⟩ f
      apply hi
      rw [← Scheme.Γevaluation_naturality_apply, hz, map_zero, map_zero]
    exact (Scheme.fromSpecResidueField_apply x w) ▸
      (X.evaluation_ne_zero_iff_mem_basicOpen (f w) trivial a).mp hn

end Units

variable {S : Scheme.{u}} {T U : Over S}

/-- The relative affine line, with a singleton coordinate type in the scheme universe. -/
abbrev affineLine (S : Scheme.{u}) : Over S := Over.mk (𝔸(PUnit.{u+1}; S) ↘ S)

instance affineLine_separated : IsSeparated (affineLine S).hom :=
  inferInstanceAs (IsSeparated (𝔸(PUnit.{u+1}; S) ↘ S))

/-- A relative affine coordinate is a global section on the test scheme. -/
def coordinate (T : Over S) : (T ⟶ affineLine S) ≃ Γ(T.left, ⊤) where
  toFun p := p.left.appTop (AffineSpace.coord S PUnit.unit)
  invFun t := Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{u+1} => t))
    (AffineSpace.homOfVector_over _ _)
  left_inv p := by
    ext1
    apply AffineSpace.hom_ext
    · exact (AffineSpace.homOfVector_over _ _).trans (Over.w p).symm
    · rintro ⟨⟩
      exact AffineSpace.homOfVector_appTop_coord _ _ _
  right_inv t := AffineSpace.homOfVector_appTop_coord _ (fun _ => t) PUnit.unit

theorem coordinate_comp (k : U ⟶ T) (p : T ⟶ affineLine S) :
    coordinate U (k ≫ p) = k.left.appTop (coordinate T p) := rfl

/-- The unit condition encodes disjointness of graphs, including over bases
with nilpotents or with more than one point. -/
theorem apart_iff_isUnit_sub (p q : T ⟶ affineLine S) :
    Apart p q ↔ IsUnit (coordinate T p - coordinate T q) := by
  rw [isUnit_iff_all_tests]
  constructor
  · intro h W hw f e
    let V : Over S := Over.mk (f ≫ T.hom)
    let k : V ⟶ T := Over.homMk f rfl
    apply h V hw k
    apply (coordinate V).injective
    rw [coordinate_comp, coordinate_comp]
    exact sub_eq_zero.mp ((map_sub f.appTop.hom _ _).symm.trans e)
  · intro h V hv k e
    apply h V.left hv k.left
    rw [map_sub, ← coordinate_comp, ← coordinate_comp, e, sub_self]

end Nyll.ModuliOfCurves.GenusZero
