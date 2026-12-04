/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Frobenius.GeometricSectionActions

/-! # Transport of geometric section classes -/

public section

open ProCGroups

namespace AnabelianGeometry.FiniteField.ArithmeticSection

section Transport

variable {P Q Γ : Type*} [Group P] [Group Q] [TopologicalSpace P] [TopologicalSpace Q]
  [Group Γ] [TopologicalSpace Γ] {π : P →ₜ* Γ} {π' : Q →ₜ* Γ}
  (e : P ≃ₜ* Q) (he : ∀ p, π' (e p) = π p) (G : OpenSubgroup Γ)

private theorem transport_sectionClass_rel {s t : ArithmeticSection π G}
    (h : (geometricConjugacySetoid π G).r s t) :
    (geometricConjugacySetoid π' G).r (s.transport e he) (t.transport e he) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨⟨e c.val, (he c.val).trans c.property⟩, fun g => ?_⟩
  change e (t.hom g) = e c.val * e (s.hom g) * (e c.val)⁻¹
  exact (congrArg e (hc g)).trans (by rw [map_mul, map_mul, map_inv])

/-- An arithmetic isomorphism gives an equivalence of geometric section classes. -/
def geometricSectionClassesTransportEquiv :
    Quotient (geometricConjugacySetoid π G) ≃ Quotient (geometricConjugacySetoid π' G) := by
  let E := transportEquiv e he (G := G)
  refine Quotient.congr E fun s t => ⟨transport_sectionClass_rel e he G, ?_⟩
  intro h
  have he' (q : Q) : π (e.symm q) = π' q :=
    (he (e.symm q)).symm.trans (congrArg π' (e.apply_symm_apply q))
  have h' := transport_sectionClass_rel e.symm he' G h
  change (geometricConjugacySetoid π G).r (E.symm (E s)) (E.symm (E t)) at h'
  simpa only [Equiv.symm_apply_apply] using h'

/-- On a representative, the class map is composition with the marked isomorphism. -/
theorem geometricSectionClassesTransportEquiv_apply (s : ArithmeticSection π G) :
    geometricSectionClassesTransportEquiv e he G (Quotient.mk _ s) =
      Quotient.mk _ (s.transport e he) := by
  unfold geometricSectionClassesTransportEquiv
  rfl

/-- The class comparison commutes with restriction to any smaller arithmetic subgroup. -/
theorem geometricSectionClassesTransportEquiv_restrict
    {H : OpenSubgroup Γ} (hHG : H ≤ G) (x : Quotient (geometricConjugacySetoid π G)) :
    geometricSectionClassesTransportEquiv e he H (restrictGeometricSectionClasses π hHG x) =
      restrictGeometricSectionClasses π' hHG (geometricSectionClassesTransportEquiv e he G x) := by
  refine Quotient.inductionOn x fun s => ?_
  apply congrArg (Quotient.mk _)
  apply ArithmeticSection.ext
  ext g
  rfl


end Transport

section Action

variable {P Q Γ : Type*} [Group P] [Group Q] [TopologicalSpace P] [TopologicalSpace Q]
  [IsTopologicalGroup P] [IsTopologicalGroup Q] [CommGroup Γ] [TopologicalSpace Γ]
  {π : P →ₜ* Γ} {π' : Q →ₜ* Γ} (e : P ≃ₜ* Q) (he : ∀ p, π' (e p) = π p)
  (G : OpenSubgroup Γ)

/-- Transport of geometric section classes is equivariant for the arithmetic action. -/
theorem geometricSectionClassesTransportEquiv_arithmeticAction
    (hπ : Function.Surjective π) (hπ' : Function.Surjective π')
    (γ : Γ ⧸ G.toSubgroup) (x : Quotient (geometricConjugacySetoid π G)) :
    geometricSectionClassesTransportEquiv e he G (geometricSectionArithmeticAction π G hπ γ x) =
      geometricSectionArithmeticAction π' G hπ' γ
        (geometricSectionClassesTransportEquiv e he G x) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective G.toSubgroup γ
  obtain ⟨c, rfl⟩ := hπ g
  rw [geometricSectionArithmeticAction_apply_lift π G hπ,
    ← he c, geometricSectionArithmeticAction_apply_lift π' G hπ']
  refine Quotient.inductionOn x fun s => ?_
  simp only [conjugateGeometricSectionClasses_apply, geometricSectionClassesTransportEquiv_apply]
  apply congrArg (Quotient.mk _)
  apply ArithmeticSection.ext
  ext δ
  simp only [transport_apply, conjugateSection_apply, map_mul, map_inv]

end Action

end AnabelianGeometry.FiniteField.ArithmeticSection
