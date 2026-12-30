/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Restriction.RestrictAlongSurjective
public import Nyll.AlgebraicCurves.Places.RingEquiv
public import Nyll.AnabelianGeometry.FunctionField.GraphFixedField

/-! # Descending a graph from two Galois projections -/

public section

universe u

open AlgebraicCurve Filter

namespace AnabelianGeometry.FunctionField

variable {K F G L : Type u} [Field K] [Field F] [Algebra K F]
  [Field G] [Algebra K G] [Field L] [Algebra K L]

/-- Identical images of two field embeddings identify the fields themselves. -/
theorem exists_algEquiv_of_fieldRange_eq (f : F →ₐ[K] L) (g : G →ₐ[K] L)
    (h : f.fieldRange = g.fieldRange) :
    ∃ ψ : F ≃ₐ[K] G, ∀ x, g (ψ x) = f x := by
  let d := f.equivFieldRange.trans (IntermediateField.equivOfEq h)
  refine ⟨d.trans g.equivFieldRange.symm, fun x => ?_⟩
  exact congrArg Subtype.val (g.equivFieldRange.apply_symm_apply (d x))

/-- A common field embedding identifies the normalized orders of the restrictions. -/
theorem ord_restrictAlong_of_algEquiv (f : F →ₐ[K] L) (g : G →ₐ[K] L)
    (hf : f.toRingHom.IsIntegral) (hg : g.toRingHom.IsIntegral)
    (ψ : F ≃ₐ[K] G) (hψ : ∀ x, g (ψ x) = f x) (W : Place K L) (x : F) :
    (W.restrictAlong g hg).ord (ψ x) = (W.restrictAlong f hf).ord x := by
  have h : W.restrictAlong g hg =
      Place.congrRingEquiv ψ.toRingEquiv ψ.commutes (W.restrictAlong f hf) := by
    apply Place.ext
    refine SetLike.ext fun y => ?_
    change g y ∈ W.toValuationSubring ↔ f (ψ.symm y) ∈ W.toValuationSubring
    rw [← hψ, ψ.apply_symm_apply]
  rw [h]
  exact Place.ord_congrRingEquiv ψ.toRingEquiv ψ.commutes _ _

/-- A cofinite graph on a common Galois cover descends to a field isomorphism
matching both projections and realizing the graph cofinitely in normalized orders. -/
theorem exists_algEquiv_of_galois_graph
    [IsAlgClosed K] [IsCurveOver K L] [Infinite (Place K L)]
    (e : Place K F ≃ Place K G) (f : F →ₐ[K] L) (g : G →ₐ[K] L)
    (hf : f.toRingHom.IsIntegral) (hg : g.toRingHom.IsIntegral)
    (hfin : FiniteAlong K f) (hgin : FiniteAlong K g)
    (hfsep : SeparableAlong K f)
    (hfgal : @IsGalois F _ L _ (algebraAlong f))
    (hggal : @IsGalois G _ L _ (algebraAlong g))
    (he : ∀ᶠ W : Place K L in cofinite, e (W.restrictAlong f hf) = W.restrictAlong g hg) :
    ∃ ψ : F ≃ₐ[K] G, (∀ x, g (ψ x) = f x) ∧
      ∀ᶠ P in cofinite, ∀ a : F, (e P).ord (ψ a) = P.ord a := by
  have he' : ∀ᶠ W : Place K L in cofinite,
      e.symm (W.restrictAlong g hg) = W.restrictAlong f hf :=
    he.mono fun _ h => e.symm_apply_eq.mpr h.symm
  have h₁ := fieldRange_le_of_eventually_graph e f g hf hg hfin hfgal he
  have h₂ := fieldRange_le_of_eventually_graph e.symm g f hg hf hgin hggal he'
  obtain ⟨ψ, hψ⟩ := exists_algEquiv_of_fieldRange_eq f g (le_antisymm h₂ h₁)
  refine ⟨ψ, hψ, ?_⟩
  have hs := Place.restrictAlong_surjective f hf hfin hfsep
  apply Filter.Eventually.filter_mono hs.le_map_cofinite
  rw [Filter.eventually_map]
  filter_upwards [he] with W hW
  intro a
  rw [hW]
  exact ord_restrictAlong_of_algEquiv f g hf hg ψ hψ W a

end AnabelianGeometry.FunctionField
