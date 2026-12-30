/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafCoherence

/-!
# Coherence and support of the pushforward of the structure sheaf

For a closed immersion, the pushforward has finite sections on affine opens.
Its sections vanish on opens disjoint from the image.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.OModulePresheaf

/-- The pushforward of the structure sheaf is coherent, quasi-coherent,
and supported on the image. -/
theorem isCoherent_isQuasicoherent_supportedIn_pushforwardUnit
    {R : Type u} [CommRing R] {V Z : Scheme.{u}} (π : V ⟶ Spec (.of R)) (ι : Z ⟶ V)
      [IsClosedImmersion ι] :
    (OModulePresheaf.pushforwardUnit π ι).IsCoherent ∧ (OModulePresheaf.pushforwardUnit π
      ι).IsQuasicoherent ∧
      (OModulePresheaf.pushforwardUnit π ι).SupportedIn ⟨Set.range ι.base,
        ι.isClosedEmbedding.isClosed_range⟩ := by
  refine ⟨isCoherent_pushforward ι (unit (ι ≫ π)) (isCoherent_unit (ι ≫ π)),
    isQuasicoherent_pushforward ι (unit (ι ≫ π)) (isQuasicoherent_unit (ι ≫ π)), ?_⟩
  intro U hU
  have hdis : Disjoint (U.val : Set V) (Set.range ι.base) := Set.disjoint_iff_inter_eq_empty.mpr hU
  have hEmpty : ι ⁻¹ᵁ U.val = ⊥ := by
    apply Opens.ext
    change ι.base ⁻¹' (U.val : Set V) = ∅
    exact Set.preimage_eq_empty hdis
  change Subsingleton Γ(Z, ι ⁻¹ᵁ U.val)
  rw [hEmpty]
  infer_instance

end AlgebraicGeometry.OModulePresheaf
