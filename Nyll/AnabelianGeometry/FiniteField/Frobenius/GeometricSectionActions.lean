/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Frobenius.SectionFrobeniusEquivalence

/-! # Arithmetic action on section classes over finite fields -/

public section

open ProCGroups

namespace AnabelianGeometry.FiniteField.ArithmeticSection

variable {P Γ : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CommGroup Γ] [TopologicalSpace Γ] (π : P →ₜ* Γ) (G : OpenSubgroup Γ)

local notation "Classes" => Quotient (geometricConjugacySetoid π G)

/-- Conjugate a section by a specified lift in the total group. -/
@[expose] def conjugateSection (c : P) (s : ArithmeticSection π G) : ArithmeticSection π G :=
  s.transport (specifiedInnerContinuousMulEquiv c) fun x => by
    change π (c * x * c⁻¹) = π x
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]

/-- The values of the conjugated section use the same specified lift. -/
theorem conjugateSection_apply (c : P) (s : ArithmeticSection π G) (g : G) :
    (conjugateSection π G c s).hom g = c * s.hom g * c⁻¹ := rfl

/-- Conjugation by a specified lift on geometric conjugacy classes. -/
@[expose] def conjugateGeometricSectionClasses (c : P) : Classes → Classes :=
  Quotient.map (conjugateSection π G c) fun s t ⟨d, h⟩ => by
    let e : π.toMonoidHom.ker := MulAut.conjNormal c d
    refine ⟨e, fun γ => ?_⟩
    change c * t.hom γ * c⁻¹ =
      (c * d.val * c⁻¹) * (c * s.hom γ * c⁻¹) * (c * d.val * c⁻¹)⁻¹
    have hγ : t.hom γ = d.val * s.hom γ * d.val⁻¹ := h γ
    rw [hγ]
    group

/-- Conjugation of a class is represented by conjugation of its section. -/
theorem conjugateGeometricSectionClasses_apply (c : P) (s : ArithmeticSection π G) :
    conjugateGeometricSectionClasses π G c (Quotient.mk _ s) =
      Quotient.mk _ (conjugateSection π G c s) := rfl

/-- Conjugation acts on the geometric classes by the total group. -/
@[instance_reducible]
def geometricSectionClassesMulAction : MulAction P Classes where
  smul := conjugateGeometricSectionClasses π G
  one_smul x := Quotient.inductionOn x fun s => by
    apply congrArg (Quotient.mk _)
    apply ArithmeticSection.ext
    ext γ
    change (1 : P) * s.hom γ * 1⁻¹ = s.hom γ
    simp only [one_mul, inv_one, mul_one]
  mul_smul c d x := Quotient.inductionOn x fun s => by
    apply congrArg (Quotient.mk _)
    apply ArithmeticSection.ext
    ext γ
    change c * d * s.hom γ * (c * d)⁻¹ = c * (d * s.hom γ * d⁻¹) * c⁻¹
    group

/-- A lift of an element of the section domain acts trivially on geometric classes. -/
theorem conjugateGeometricSectionClasses_eq_self_of_mem (c : P) (hc : π c ∈ G)
    (x : Classes) : conjugateGeometricSectionClasses π G c x = x := by
  refine Quotient.inductionOn x fun s => Eq.symm (Quotient.sound ?_)
  let γ : G := ⟨π c, hc⟩
  let d := s.hom γ
  have hd : π d = π c := s.over γ
  let e : π.toMonoidHom.ker := ⟨c * d⁻¹, by
    change π (c * d⁻¹) = 1
    rw [map_mul, map_inv, hd, mul_inv_cancel]⟩
  refine ⟨e, fun δ => ?_⟩
  have hcomm : Commute d (s.hom δ) := (Commute.all γ δ).map s.hom
  change c * s.hom δ * c⁻¹ = (c * d⁻¹) * s.hom δ * (c * d⁻¹)⁻¹
  calc
    _ = c * (s.hom δ * d⁻¹) * d * c⁻¹ := by group
    _ = c * (d⁻¹ * s.hom δ) * d * c⁻¹ := by rw [hcomm.inv_left.eq]
    _ = _ := by group


private def arithmeticClassProjection : P →* Γ ⧸ G.toSubgroup :=
  (QuotientGroup.mk' G.toSubgroup).comp π.toMonoidHom

omit [IsTopologicalGroup P] in
private theorem arithmeticClassProjection_surjective (hπ : Function.Surjective π) :
    Function.Surjective (arithmeticClassProjection π G) := by
  intro z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective G.toSubgroup z
  obtain ⟨c, hc⟩ := hπ g
  exact ⟨c, congrArg (QuotientGroup.mk' G.toSubgroup) hc⟩

private def conjugationPerm : P →* Equiv.Perm Classes :=
  let := geometricSectionClassesMulAction π G
  MulAction.toPermHom P Classes

private theorem arithmeticClassProjection_ker_le :
    (arithmeticClassProjection π G).ker ≤ (conjugationPerm π G).ker := by
  intro c hc
  apply Equiv.ext
  intro x
  exact conjugateGeometricSectionClasses_eq_self_of_mem π G c
    ((QuotientGroup.eq_one_iff (N := G.toSubgroup) (π c)).mp hc) x

/-- The finite arithmetic quotient acts by geometric section-class permutations. -/
noncomputable def geometricSectionArithmeticAction (hπ : Function.Surjective π) :
    (Γ ⧸ G.toSubgroup) →* Equiv.Perm Classes :=
  (QuotientGroup.lift (arithmeticClassProjection π G).ker (conjugationPerm π G)
    (arithmeticClassProjection_ker_le π G)).comp
    (QuotientGroup.quotientKerEquivOfSurjective (arithmeticClassProjection π G)
      (arithmeticClassProjection_surjective π G hπ)).symm.toMonoidHom

/-- The descended action evaluated at an arithmetic class is conjugation by any lift. -/
theorem geometricSectionArithmeticAction_apply_lift (hπ : Function.Surjective π)
    (c : P) (x : Classes) :
    geometricSectionArithmeticAction π G hπ (QuotientGroup.mk' G.toSubgroup (π c)) x =
      conjugateGeometricSectionClasses π G c x := by
  let ρ := arithmeticClassProjection π G
  let e := QuotientGroup.quotientKerEquivOfSurjective ρ
    (arithmeticClassProjection_surjective π G hπ)
  have h : e.symm (ρ c) = QuotientGroup.mk c :=
    e.symm_apply_eq.mpr rfl
  change (QuotientGroup.lift ρ.ker (conjugationPerm π G)
    (arithmeticClassProjection_ker_le π G) (e.symm (ρ c))) x = _
  rw [h, QuotientGroup.lift_mk]
  rfl

/-- Conjugation and restriction commute on the geometric conjugacy classes. -/
theorem restrictGeometricSectionClasses_conjugate {H : OpenSubgroup Γ}
    (hHG : H ≤ G) (c : P) (x : Classes) :
    restrictGeometricSectionClasses π hHG (conjugateGeometricSectionClasses π G c x) =
      conjugateGeometricSectionClasses π H c (restrictGeometricSectionClasses π hHG x) := by
  refine Quotient.inductionOn x fun s => ?_
  apply congrArg (Quotient.mk _)
  apply ArithmeticSection.ext
  ext γ
  rfl

end AnabelianGeometry.FiniteField.ArithmeticSection
