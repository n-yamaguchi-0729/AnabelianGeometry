/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-! # Geometric connectedness of a nonempty open over a field -/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- A field-valued point witnesses that the open subscheme is nonempty.
Its ambient scheme is integral by geometric integrality over the field. -/
theorem GeometricallyIntegral.isIntegral_of_open_point
    {k Ω : Type u} [Field k] [Field Ω] {X C : Scheme.{u}}
    (j : X ⟶ C) (c : C ⟶ Spec (.of k)) [IsOpenImmersion j] [GeometricallyIntegral c]
    (x : Spec (.of Ω) ⟶ X) : IsIntegral X := by
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : Nonempty X := ⟨x (IsLocalRing.closedPoint Ω)⟩
  exact isIntegral_of_isOpenImmersion j

/-- Any nonempty open of a geometrically integral scheme over a field
is geometrically connected over that field. -/
theorem GeometricallyIntegral.geometricallyConnected_of_open
    {k : Type u} [Field k] {X C : Scheme.{u}} [Nonempty X]
    (j : X ⟶ C) (c : C ⟶ Spec (.of k)) [IsOpenImmersion j] [GeometricallyIntegral c] :
    GeometricallyConnected (j ≫ c) := by
  have : Surjective (j ≫ c) :=
    ⟨fun u ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ u⟩⟩
  have : GeometricallyIntegral (j ≫ c) := GeometricallyIntegral.comp_of_isOpenImmersion j c
  exact geometricallyConnected_of_geometricallyIrreducible _

end AlgebraicGeometry
