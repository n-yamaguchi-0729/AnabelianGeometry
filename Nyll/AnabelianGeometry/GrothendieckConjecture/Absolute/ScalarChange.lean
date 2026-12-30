/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.Repointing
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Transport of geometric hypotheses across the reconstructed field isomorphism -/

public section

open AlgebraicGeometry CategoryTheory

namespace AnabelianGeometry.Absolute

universe u

variable {k l : Type u} [Field k] [Field l] (r : l ≃+* k)
    {X Y : Scheme.{u}} (f : Y ⟶ Spec (.of l))

theorem changeField_comp (j : X ⟶ Y) :
    j ≫ changeField r f = changeField r (j ≫ f) :=
  (Category.assoc j f _).symm

/-- Properties stable under base change are unchanged by replacing
the structure map with its composite with a base isomorphism. -/
theorem changeField_iff (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] :
    P (changeField r f) ↔ P f := by
  let e := Scheme.Spec.mapIso r.symm.toCommRingCatIso.op
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact P.cancel_right_of_respectsIso f e.hom

instance [IsProper f] : IsProper (changeField r f) :=
  (changeField_iff r f @IsProper).mpr inferInstance

instance (n : ℕ) [SmoothOfRelativeDimension n f] :
    SmoothOfRelativeDimension n (changeField r f) :=
  (changeField_iff r f (@SmoothOfRelativeDimension n)).mpr inferInstance

instance [GeometricallyConnected f] : GeometricallyConnected (changeField r f) :=
  (changeField_iff r f @GeometricallyConnected).mpr inferInstance

instance [GeometricallyIntegral f] : GeometricallyIntegral (changeField r f) :=
  (changeField_iff r f @GeometricallyIntegral).mpr inferInstance

end AnabelianGeometry.Absolute
