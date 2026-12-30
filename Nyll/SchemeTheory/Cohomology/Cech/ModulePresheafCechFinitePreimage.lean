/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.RingTheory.Finiteness.Basic
import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafCoherence

/-! # Descent of Čech finiteness to a closed subscheme -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.OModulePresheaf

/-- A strict decrease inside a closed immersion gives a strict decrease
inside the ambient support. -/
private theorem image_lt_support {V Z : Scheme.{u}} (i : Z ⟶ V) [IsClosedImmersion i]
    (T : Closeds V) (range : Set.range i.base = (T : Set V))
    (Y : Closeds Z) (h : Y < ⊤) :
    (⟨i.base '' Y, i.isClosedEmbedding.isClosedMap _ Y.isClosed'⟩ : Closeds V) < T := by
  refine lt_of_le_of_ne ?_ ?_
  · change i.base '' (Y : Set Z) ⊆ (T : Set V)
    rw [← range]
    exact Set.image_subset_range _ _
  · intro eq
    have same : i.base '' (Y : Set Z) = i.base '' Set.univ := by
      rw [Set.image_univ, range]
      exact congrArg (fun U : Closeds V => (U : Set V)) eq
    have cancel := congrArg (Set.preimage i.base) same
    rw [Set.preimage_image_eq _ i.isClosedEmbedding.injective,
      Set.preimage_image_eq _ i.isClosedEmbedding.injective] at cancel
    exact h.ne (SetLike.coe_injective cancel)

theorem cechFinite_preimage_of_ih
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) (K : V.OrderedAffineCover)
    {Z₀ : TopologicalSpace.Closeds V}
    (ih : ∀ Y' < Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y'
      → G.CechFinite K)
    (F : OModulePresheaf ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π))
    (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent)
    (Y' : TopologicalSpace.Closeds (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme) (hY' : Y'
      < ⊤)
    (hFs : F.SupportedIn Y') :
    F.CechFinite (K.preimage (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι) := by
  let i := (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
  have small := image_lt_support i Z₀ ((Scheme.IdealSheafData.range_subschemeι _).trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal Z₀)) Y' hY'
  apply (cechFinite_pushforward_iff i F K).mp
  refine ih _ small _ (isCoherent_pushforward i F hFc) (isQuasicoherent_pushforward i F hFq) ?_
  intro U disj
  apply hFs ⟨i ⁻¹ᵁ U.val, U.property.preimage i⟩
  rw [Set.eq_empty_iff_forall_notMem] at disj ⊢
  exact fun x hx => disj (i x) ⟨hx.1, Set.mem_image_of_mem i.base hx.2⟩

end AlgebraicGeometry.OModulePresheaf
