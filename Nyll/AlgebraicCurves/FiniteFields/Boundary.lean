/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Curves.WeilBound.FrobeniusTwistPoints
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
public import Nyll.AlgebraicCurves.Models.Charts.FiniteComplIsOpen

/-! # Finiteness of the geometric boundary of a curve -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.WeilBound Stacks.EtaleCohomology

namespace AlgebraicCurve

/-- Only finitely many geometric points of a smooth proper geometrically
integral curve lie outside a given nonempty open. -/
theorem finite_geometric_points_outside
    {κ : Type u} [Field κ] {Z : Scheme.{u}} (r : Z ⟶ Spec (.of κ))
    [IsProper r] [Smooth r] [IsCurve κ r] [GeometricallyIntegral r]
    (Ω : Type u) [Field Ω] [Algebra κ Ω] [IsAlgClosed Ω]
    (U : Z.Opens) (hU : (U : Set Z).Nonempty) :
    {z : fieldValuedPoints r Ω | ¬ Set.range z.val ⊆ U}.Finite := by
  have : SmoothOfRelativeDimension 1 r := smoothOfRelativeDimension_one_of_isCurve κ r
  have : Surjective (baseMap κ Ω) :=
    ⟨fun _ ↦ ⟨IsLocalRing.closedPoint Ω, Subsingleton.elim _ _⟩⟩
  let q := pullback.snd r (baseMap κ Ω)
  let i := pullback.fst r (baseMap κ Ω)
  have : IsIntegral (geometricBaseChange Ω r) :=
    GeometricallyIntegral.isIntegral_of_subsingleton q
  let V := i ⁻¹ᵁ U
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, hy⟩ := i.surjective x
  have hV : (V : Set (geometricBaseChange Ω r)).Nonempty :=
    ⟨y, show i y ∈ U from hy.symm ▸ hx⟩
  have hf := finite_compl_of_isOpen q V hV
  let e := closedPointsEquiv Ω r
  refine Set.Finite.of_injOn (f := fun z ↦ (e.symm z).val) ?_ ?_ hf
  · intro z hz
    obtain ⟨w, rfl⟩ := e.surjective z
    change (e.symm (e w)).val ∈ (V : Set _)ᶜ
    rw [e.symm_apply_apply]
    intro hw
    apply hz
    rintro _ ⟨a, rfl⟩
    change i (pointOfClosedPoint q w.val w.property a) ∈ U
    exact (congrArg (fun a ↦ i a ∈ U) (pointOfClosedPoint_apply q w.val w.property a)).mpr hw
  · intro a _ b _ hab
    exact e.symm.injective (Subtype.ext hab)

end AlgebraicCurve
