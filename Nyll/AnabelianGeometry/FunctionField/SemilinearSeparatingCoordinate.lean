/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Finiteness.Basic

/-! # Separating coordinates and changes of the constant field -/

public section

open IntermediateField

namespace AnabelianGeometry.FunctionField

variable {K G H : Type*} [Field K] [Field G] [Field H] [Algebra K G] [Algebra K H]
  (σ : K ≃+* K) (τ : G ≃+* H) (ht : ∀ a, τ (algebraMap K G a) = algebraMap K H (σ a))

include ht in
private theorem semilinear_mem_coordinate (y z : G) :
    τ z ∈ K⟮τ y⟯ ↔ z ∈ K⟮y⟯ := by
  have hi : τ.toRingHom '' Set.range (algebraMap K G) = Set.range (algebraMap K H) := by
    ext w
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨σ a, (ht a).symm⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, rfl⟩ := σ.surjective a
      exact ⟨_, ⟨b, rfl⟩, ht b⟩
  have hm : (K⟮y⟯).toSubfield.map τ.toRingHom = (K⟮τ y⟯).toSubfield := by
    rw [adjoin_toSubfield, adjoin_toSubfield, RingHom.map_field_closure,
      Set.image_union, hi, Set.image_singleton]
    rfl
  change τ.toRingHom z ∈ (K⟮τ y⟯).toSubfield ↔ z ∈ (K⟮y⟯).toSubfield
  rw [← hm, Subfield.map_mem_map]

include ht in
/-- The simple function subfields in a semilinear square correspond by restriction. -/
theorem exists_semilinear_coordinate_equiv (y : G) :
    ∃ u : K⟮y⟯ ≃+* K⟮τ y⟯,
      (algebraMap K⟮τ y⟯ H).comp u.toRingHom = τ.toRingHom.comp (algebraMap K⟮y⟯ G) := by
  have h := semilinear_mem_coordinate σ τ ht y
  let u : K⟮y⟯ ≃+* K⟮τ y⟯ :=
    { toFun := fun z => ⟨τ z.val, (h z.val).mpr z.property⟩
      invFun := fun z => ⟨τ.symm z.val, (h _).mp (by
        rw [τ.apply_symm_apply]
        exact z.property)⟩
      left_inv := fun z => Subtype.ext (τ.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (τ.apply_symm_apply z.val)
      map_add' := fun a b => Subtype.ext (map_add τ a.val b.val)
      map_mul' := fun a b => Subtype.ext (map_mul τ a.val b.val) }
  exact ⟨u, RingHom.ext fun _ => rfl⟩

include ht in
/-- The prescribed coordinate remains transcendental, finite and separating
under a simultaneous change of fields. -/
theorem semilinear_separating_coordinate {y : G} (hy : Transcendental K y)
    (hyf : FiniteDimensional K⟮y⟯ G) (hys : Algebra.IsSeparable K⟮y⟯ G) :
    Transcendental K (τ y) ∧ FiniteDimensional K⟮τ y⟯ H ∧ Algebra.IsSeparable K⟮τ y⟯ H := by
  obtain ⟨u, hu⟩ := exists_semilinear_coordinate_equiv σ τ ht y
  have h : (algebraMap K H).comp σ.toRingHom = τ.toRingHom.comp (algebraMap K G) :=
    RingHom.ext fun a => (ht a).symm
  exact ⟨(transcendental_ringHom_iff_of_comp_eq σ τ τ.injective h).mpr hy,
    Module.Finite.of_equiv_equiv u τ hu, Algebra.IsSeparable.of_equiv_equiv u τ hu⟩

end AnabelianGeometry.FunctionField
