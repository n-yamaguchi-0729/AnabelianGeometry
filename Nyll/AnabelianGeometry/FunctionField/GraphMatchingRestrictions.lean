/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FunctionField.GraphFiniteFamilies
public import Nyll.AnabelianGeometry.FunctionField.GraphGaloisProjection

/-! # Graph descent over a common separating subfield -/

public section

universe u

open AlgebraicCurve Filter

namespace AnabelianGeometry.FunctionField

/-- A common Galois overfield turns equality on the base of a pencil into
membership in one of finitely many correspondences. -/
theorem exists_algEquiv_of_matching_restrictions
    {K R F G L : Type u} [Field K] [IsAlgClosed K] [Field R] [Algebra K R]
    [Field F] [Algebra K F] [Algebra R F] [IsScalarTower K R F] [FiniteDimensional R F]
    [Field G] [Algebra K G] [Algebra R G] [IsScalarTower K R G] [FiniteDimensional R G]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower K R L]
    [FiniteDimensional R L] [IsGalois R L]
    [IsCurveOver K L] [Algebra.EssFiniteType K L] [Infinite (Place K L)]
    (e : Place K F ≃ Place K G) (hgraph : CoveredByCorrespondences e → GraphPersistence e)
    (f : F →ₐ[R] L) (g : G →ₐ[R] L) (t : R)
    (hres : ∀ᶠ P in cofinite, (e P).restrict R = P.restrict R) :
    ∃ ψ : F ≃ₐ[K] G, ψ (algebraMap R F t) = algebraMap R G t ∧
      ∀ᶠ P in cofinite, ∀ a : F, (e P).ord (ψ a) = P.ord a := by
  let u := f.restrictScalars K
  let v (σ : L ≃ₐ[R] L) := (σ.toAlgHom.comp g).restrictScalars K
  obtain ⟨hf, hfin, hfsep, hfgal⟩ := galois_projection K f
  have hu (σ : L ≃ₐ[R] L) := galois_projection K (σ.toAlgHom.comp g)
  have hg (σ : L ≃ₐ[R] L) : (v σ).toRingHom.IsIntegral := (hu σ).1
  have hlift : ∀ᶠ W : Place K L in cofinite,
      ∃ σ, e (W.restrictAlong u hf) = W.restrictAlong (v σ) (hg σ) := by
    filter_upwards [(tendsto_restrictAlong_cofinite u hf).eventually hres] with W hW
    obtain ⟨σ, hσ⟩ := exists_conjugate_projection g hg W (e (W.restrictAlong u hf))
      (hW.trans (restrict_projection f hf W))
    exact ⟨σ, hσ.symm⟩
  refine exists_algEquiv_of_galois_family e u v hf hg hfin (fun σ => (hu σ).2.1)
    hfsep (fun σ => (hu σ).2.2.1) hlift hgraph hfgal (fun σ => (hu σ).2.2.2) ?_
  intro σ
  exact (f.commutes t).trans ((σ.toAlgHom.comp g).commutes t).symm

end AnabelianGeometry.FunctionField
