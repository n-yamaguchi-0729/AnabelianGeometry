/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.FiniteProjections
public import Nyll.NeukirchUchida.Positive.Alignment
public import Nyll.NeukirchUchida.Positive.ProjectedMatches
public import Nyll.NeukirchUchida.Positive.GeometricBoundDimension

/-! # The induction step for positive characteristic -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField
open scoped Horizontal

universe u v w z

/-- Passing to the next dimension uses one choice of the coefficient
action on the entire family of matched divisors. Its determination uses
just one residue function, regardless of the later projection degrees. -/
theorem geometric_bounds_step (p d : ℕ) [Fact p.Prime]
    (ih : RealizationAt.{u, v, w, z} p (d + 1)) :
    GeometricBoundsAt.{u, v, w, z} p (d + 2) := by
  intro K L A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK hL φ
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have : CharP A p := charP_of_injective_ringHom (algebraMap (ZMod p) A).injective p
  let _ : Algebra (ZMod p) B := Algebra.compHom B (algebraMap (ZMod p) L)
  let C := algebraicClosure (ZMod p) A
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed (ZMod p)
  let b := (IsAlgClosed.lift : C →ₐ[ZMod p] B).toRingHom
  have h := align_constants (ZMod p) (ZMod p) (ZMod p) (algebraMap C A) b φ
  apply (realization_iff_finite_geometric_bounds p φ).mp
  apply realization_of_projected_matches φ ih hK hL
  rintro l U P hU hu hw ⟨x, hx⟩
  obtain ⟨e, he⟩ := exists_orbit_of_anchor ih hK hL h P hU hu hw hx
  exact ⟨_, projected_levels_of_orbit ih hK hL h P hU hu hw e he⟩

/-- A realization in dimension one suffices for all higher dimensions. -/
theorem realizationAt_of_curve (p : ℕ) [Fact p.Prime]
    (h : RealizationAt.{u, v, w, z} p 1) (d : ℕ) :
    RealizationAt.{u, v, w, z} p (d + 1) :=
  (realizationAt_induction_iff p).mpr ⟨h, fun n => geometric_bounds_step p n⟩ d

end Nyll.NeukirchUchida.Positive
