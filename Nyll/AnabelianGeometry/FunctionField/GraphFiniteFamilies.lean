/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Order.Filter.Finite
public import Nyll.AnabelianGeometry.FunctionField.GraphFieldComparison

/-! # Selecting one conjugate correspondence from a cofinite covering -/

public section

universe u

open AlgebraicCurve Filter

namespace AnabelianGeometry.FunctionField

variable {K F G L : Type u} [Field K] [Field F] [Algebra K F]
  [Field G] [Algebra K G] [Field L] [Algebra K L]
  [IsCurveOver K L] [Algebra.EssFiniteType K L]
  (e : Place K F ≃ Place K G) {ι : Type u} [Finite ι]
  (f : F →ₐ[K] L) (g : ι → G →ₐ[K] L)
  (hf : f.toRingHom.IsIntegral) (hg : ∀ i, (g i).toRingHom.IsIntegral)
  (hfin : FiniteAlong K f) (hgin : ∀ i, FiniteAlong K (g i))
  (hfsep : SeparableAlong K f) (hgsep : ∀ i, SeparableAlong K (g i))
  (hlift : ∀ᶠ W : Place K L in cofinite,
    ∃ i, e (W.restrictAlong f hf) = W.restrictAlong (g i) (hg i))

include hfin hgin hfsep hgsep hlift in
/-- Descend the pointwise covering condition from the common cover to the source. -/
theorem coveredByCorrespondences_of_lift : CoveredByCorrespondences e := by
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ι, inferInstance,
    f, g, hf, hg, hfin, hgin, hfsep, hgsep, ?_⟩
  have hs := Place.restrictAlong_surjective f hf hfin hfsep
  apply Filter.Eventually.filter_mono hs.le_map_cofinite
  rw [Filter.eventually_map]
  filter_upwards [hlift] with W hW
  obtain ⟨i, hi⟩ := hW
  exact ⟨i, W, rfl, hi.symm⟩

include hfin hgin hfsep hgsep hlift in
/-- A finite family covers a cofinite set, so one member meets the graph
infinitely often. Persistence makes this member a cofinite graph. -/
theorem exists_algEquiv_of_galois_family [IsAlgClosed K] [Infinite (Place K L)]
    (hgraph : CoveredByCorrespondences e → GraphPersistence e)
    (hfgal : @IsGalois F _ L _ (algebraAlong f))
    (hggal : ∀ i, @IsGalois G _ L _ (algebraAlong (g i)))
    {x : F} {y : G} (hxy : ∀ i, f x = g i y) :
    ∃ ψ : F ≃ₐ[K] G, ψ x = y ∧ ∀ᶠ P in cofinite, ∀ a : F, (e P).ord (ψ a) = P.ord a := by
  have hcov := coveredByCorrespondences_of_lift e f g hf hg hfin hgin hfsep hgsep hlift
  obtain ⟨i, hi⟩ := frequently_exists.mp hlift.frequently
  have he := hgraph hcov L f (g i) hf (hg i) hfin (hgin i) hfsep (hgsep i) hi
  obtain ⟨ψ, hψ, hord⟩ := exists_algEquiv_of_galois_graph e f (g i) hf (hg i)
    hfin (hgin i) hfsep hfgal (hggal i) he
  exact ⟨ψ, (g i).injective ((hψ x).trans (hxy i)), hord⟩

end AnabelianGeometry.FunctionField
