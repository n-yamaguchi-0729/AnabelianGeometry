/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.LocalGroup
public import Nyll.NeukirchUchida.Detection.Class
public import Nyll.NeukirchUchida.Detection.OpenGroup

/-!
# Open subgroups and their fixed fields

Identify an open subgroup of the rational absolute Galois group with the
absolute Galois group of its fixed field. Restriction follows the inclusion
of subgroups.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open NumberField IsDedekindDomain IntermediateField MulAction Detection
open scoped Pointwise

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

/-- Topological isomorphisms reflect vanishing of a class. -/
theorem boundary_iff_pull {p : ℕ} (e : G ≃ₜ* H) (c : H → H → ZMod p) :
    Boundary c ↔ Boundary (fun x y ↦ c (e x) (e y)) := by
  refine ⟨fun h ↦ h.pull e.toMonoidHom e.continuous, fun h ↦ ?_⟩
  have h' : Boundary (fun x y ↦ c (e (e.symm x)) (e (e.symm y))) :=
    h.pull e.symm.toMonoidHom e.symm.continuous
  simpa only [e.apply_symm_apply] using h'

variable {A : Type*} [Field A] [CharZero A] [IsAlgClosure ℚ A]
    (U : OpenSubgroup Gal(A/ℚ))

local notation "K" => fixedField U.toSubgroup

/-- The number field cut out by an open subgroup. -/
theorem numberField_fixedField : NumberField K where
  to_finiteDimensional := finiteDimensional_fixedField_of_isOpen U.toSubgroup U.isOpen

/-- The ambient rational closure is a closure of the fixed field as well. -/
theorem isAlgClosure_fixedField : IsAlgClosure K A :=
  ⟨IsAlgClosure.isAlgClosed ℚ, Algebra.IsAlgebraic.tower_top («K» := ℚ) K⟩

attribute [local instance] numberField_fixedField isAlgClosure_fixedField

/-- Identify the absolute group acting on the ambient closure with the open subgroup. -/
noncomputable abbrev fixedFieldEquivOpen : Gal(A/K) ≃ₜ* U := openGroupEquiv U

/-- The chosen comparison of the two closures of the fixed field. -/
noncomputable abbrev stageClosureEquiv : SeparableClosure K ≃ₐ[K] A := openClosureEquiv U

/-- The open subgroup in the separable closure model for the fixed field. -/
noncomputable abbrev finiteStageEquiv : Gal(SeparableClosure K/K) ≃ₜ* U := openSeparableEquiv U

variable (P : Ideal (𝓞 A))

local notation "D" => U.toSubgroup ⊓ stabilizer Gal(A/ℚ) P

/-- Identify the local stabilizer on the ambient closure with the intersection
of the rational decomposition group and the open subgroup. -/
noncomputable def fixedFieldStabilizerEquiv :
    stabilizer Gal(A/K) P ≃ₜ* ↥D := by
  let f := fixedFieldEquivOpen U
  let g : stabilizer Gal(A/K) P →* ↥D :=
    (U.toSubgroup.subtype.comp
      (f.toMonoidHom.comp (stabilizer Gal(A/K) P).subtype)).codRestrict D
      (fun x ↦ ⟨(f x).property, x.property⟩)
  let a (y : ↥D) : U := ⟨y.val, y.property.1⟩
  have ha : Continuous a := continuous_subtypeVal.subtype_mk _
  have hback (y : ↥D) : f.symm (a y) ∈ stabilizer Gal(A/K) P := by
    change (f (f.symm (a y))).val ∈ stabilizer Gal(A/ℚ) P
    rw [f.apply_symm_apply]
    exact y.property.2
  exact {
    toFun := g
    invFun := fun y ↦ ⟨_, hback y⟩
    left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.val)
    right_inv := fun y ↦ Subtype.ext (congrArg (fun x : U ↦ x.val) (f.apply_symm_apply (a y)))
    map_mul' := map_mul g
    continuous_toFun := (continuous_subtypeVal.comp
      (f.continuous.comp continuous_subtypeVal)).subtype_mk _
    continuous_invFun := (f.symm.continuous.comp ha).subtype_mk _ }

end Nyll.NeukirchUchida.ArithmeticPlaces
