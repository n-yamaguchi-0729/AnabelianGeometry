/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IsSepClosed

/-! # Galois enlargements of an intermediate coefficient field -/

public section

noncomputable section

namespace AnabelianGeometry.WeightFiltration

open IntermediateField

/-- An extension between two finite Galois stages is itself a finite
Galois stage over the smaller one, with the same underlying field. -/
@[expose] def finiteGaloisOverStage
    {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {E F : FiniteGaloisIntermediateField k Ω} (h : E ≤ F) :
    FiniteGaloisIntermediateField E Ω := by
  let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp h)
  have : Module.Finite k L := F.finiteDimensional
  have : IsGalois k L := F.isGalois
  exact { L with
    finiteDimensional := Module.Finite.of_restrictScalars_finite k E L
    isGalois := IsGalois.tower_top_of_isGalois k E L }

/-- The finite Galois stages over the original field are cofinal in the
finite Galois extensions of any given intermediate stage. -/
theorem exists_finiteGaloisOverStage_above
    {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω]
    (E : FiniteGaloisIntermediateField k Ω) (S : FiniteGaloisIntermediateField E Ω) :
    ∃ (F : FiniteGaloisIntermediateField k Ω) (h : E ≤ F), S ≤ finiteGaloisOverStage h := by
  let S₀ := S.toIntermediateField.restrictScalars k
  have : Module.Finite E S₀ := inferInstanceAs (Module.Finite E S.toIntermediateField)
  have : Module.Finite k S₀ := Module.Finite.trans E S₀
  let F : FiniteGaloisIntermediateField k Ω :=
    { normalClosure k S₀ Ω with
      finiteDimensional := normalClosure.is_finiteDimensional k S₀ Ω
      isGalois := IsGalois.normalClosure k S₀ Ω }
  have hE : E.toIntermediateField ≤ S₀ := by
    intro z hz
    exact S.toIntermediateField.algebraMap_mem ⟨z, hz⟩
  have hSF : S₀ ≤ F.toIntermediateField := IntermediateField.le_normalClosure S₀
  have h : E ≤ F := (FiniteGaloisIntermediateField.le_iff E F).mpr (hE.trans hSF)
  exact ⟨F, h, (FiniteGaloisIntermediateField.le_iff S (finiteGaloisOverStage h)).mpr hSF⟩

end AnabelianGeometry.WeightFiltration
