/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.CyclotomicCommonLift

/-!
# Arithmetic normalizers before taking the retained quotient

The preimage of a closed candidate subgroup has exactly the preimage normalizer under a
surjective quotient map. Its arithmetic image is therefore unchanged. Thus the original full
arithmetic cover supplies common lifts for a candidate defined only in the retained
quotient.
-/

@[expose] public section

namespace AnabelianGeometry.WeightFiltration

universe u v w

variable {P : Type u} {Q : Type v} {Γ : Type w}
variable [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] [Group Γ]

/-- The actual closed preimage of a candidate in an arithmetic quotient. -/
def retainedCandidatePreimage (φ : P →ₜ* Q) (J : ClosedSubgroup Q) : ClosedSubgroup P :=
  ⟨(J : Subgroup Q).comap φ.toMonoidHom, J.isClosed'.preimage φ.continuous⟩

/-- Membership in the full normalizer is precisely membership of the original quotient image. -/
theorem retainedCandidatePreimage_mem_normalizer
    (φ : P →ₜ* Q) (hφ : Function.Surjective φ) (J : ClosedSubgroup Q) (g : P) :
    g ∈ Subgroup.normalizer (retainedCandidatePreimage φ J : Set P) ↔
      φ g ∈ Subgroup.normalizer (J : Set Q) := by
  change g ∈ Subgroup.normalizer ((J : Subgroup Q).comap φ.toMonoidHom : Set P) ↔ _
  rw [← Subgroup.comap_normalizer_eq_of_surjective (J : Subgroup Q) hφ]
  rfl

/-- The original arithmetic labels of normalizers are unchanged by the quotient. -/
theorem retainedCandidatePreimage_normalizer_label_image
    (φ : P →ₜ* Q) (hφ : Function.Surjective φ) (J : ClosedSubgroup Q) (q : Q →* Γ) :
    (Subgroup.normalizer (retainedCandidatePreimage φ J : Set P)).map
        (q.comp φ.toMonoidHom) = (Subgroup.normalizer (J : Set Q)).map q := by
  change (Subgroup.normalizer ((J : Subgroup Q).comap φ.toMonoidHom : Set P)).map
    (q.comp φ.toMonoidHom) = _
  rw [← Subgroup.comap_normalizer_eq_of_surjective (J : Subgroup Q) hφ,
    ← Subgroup.map_map, Subgroup.map_comap_eq_self_of_surjective hφ]
  rfl

/-- Normalizer-image openness needed for common lifts is inherited from the
actual retained arithmetic candidate. -/
theorem retainedCandidatePreimage_normalizer_image_isOpen
    [TopologicalSpace Γ]
    (φ : P →ₜ* Q) (hφ : Function.Surjective φ) (J : ClosedSubgroup Q) (q : Q →ₜ* Γ)
    (hopen : IsOpen ((Subgroup.normalizer (J : Set Q)).map q.toMonoidHom : Set Γ)) :
    IsOpen ((Subgroup.normalizer (retainedCandidatePreimage φ J : Set P)).map
      (q.comp φ).toMonoidHom : Set Γ) := by
  rw [show (q.comp φ).toMonoidHom = q.toMonoidHom.comp φ.toMonoidHom from rfl,
    retainedCandidatePreimage_normalizer_label_image φ hφ J q.toMonoidHom]
  exact hopen

end AnabelianGeometry.WeightFiltration
