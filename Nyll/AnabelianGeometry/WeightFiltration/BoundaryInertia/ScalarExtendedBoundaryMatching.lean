/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ProjectiveLine.ConfigurationScalarExtension

/-!
# Matched boundary labels over a larger coefficient field

The original boundary equivalence transfers to the actual new configurations.
The coefficient map preserves the three normalized labels individually.
-/

@[expose] public section

noncomputable section

open AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.WeightFiltration

universe u

variable (E L : Type u) [Field E] [Field L] [Algebra E L]

/-- The original label with its actual extended coordinates. -/
def configurationScalarExtensionLabels (s : Finset (Projectivization E (E × E))) :
    s ≃ configurationScalarExtension E L s :=
  Finset.equivMap ⟨projectiveFieldMap (algebraMap E L), projectiveFieldMap_injective _⟩ s

@[simp]
theorem configurationScalarExtensionLabels_apply_val
    (s : Finset (Projectivization E (E × E))) (x : s) :
    (configurationScalarExtensionLabels E L s x).val = projectiveFieldMap (algebraMap E L) x.val :=
  rfl

/-- Move the original correspondence along both actual coordinate maps. -/
def configurationScalarExtensionMatching
    {s t : Finset (Projectivization E (E × E))} (τ : s ≃ t) :
    configurationScalarExtension E L s ≃ configurationScalarExtension E L t :=
  (configurationScalarExtensionLabels E L s).symm.trans
    (τ.trans (configurationScalarExtensionLabels E L t))

@[simp]
theorem configurationScalarExtensionMatching_apply
    {s t : Finset (Projectivization E (E × E))} (τ : s ≃ t) (x : s) :
    configurationScalarExtensionMatching E L τ (configurationScalarExtensionLabels E L s x) =
      configurationScalarExtensionLabels E L t (τ x) := by
  simp only [configurationScalarExtensionMatching, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Any prescribed affine coordinate scalar-extends through the same map as
the labels of the configuration. -/
theorem configurationScalarExtensionLabels_of_affinePoint
    (s : Finset (Projectivization E (E × E))) (x : s) (a : E) (hx : x.val = affinePoint a) :
    (configurationScalarExtensionLabels E L s x).val = affinePoint (algebraMap E L a) := by
  rw [configurationScalarExtensionLabels_apply_val, hx, projectiveFieldMap_affinePoint]

theorem configurationScalarExtensionLabels_of_infinityPoint
    (s : Finset (Projectivization E (E × E))) (x : s) (hx : x.val = infinityPoint) :
    (configurationScalarExtensionLabels E L s x).val = infinityPoint := by
  rw [configurationScalarExtensionLabels_apply_val, hx, projectiveFieldMap_infinityPoint]

end AnabelianGeometry.WeightFiltration
