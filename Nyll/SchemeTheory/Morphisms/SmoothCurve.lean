/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-! # Integral smooth curves over fields -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- A separated, quasi-compact smooth scheme of relative dimension one
over a field is a curve when its total space is integral. -/
theorem SmoothOfRelativeDimension.isCurve
    {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))
    [IsSeparated p] [QuasiCompact p] [SmoothOfRelativeDimension 1 p] : IsCurve k p := by
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  refine { toIsVariety := { toIsIntegral := inferInstance }, topologicalKrullDim_eq_one := ?_ }
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension p 1, Nat.cast_one]

end AlgebraicGeometry
