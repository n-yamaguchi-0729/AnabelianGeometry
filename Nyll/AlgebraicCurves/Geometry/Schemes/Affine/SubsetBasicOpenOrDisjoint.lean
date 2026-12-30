/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Properties
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
import Nyll.SchemeTheory.Divisors.IsIntegralSubschemeVanishingIdeal

/-! # Principal opens on proper irreducible closed sets -/

@[expose] public section

namespace AlgebraicGeometry.Scheme

open CategoryTheory

universe u

theorem subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [IsProper t] (Z : Set X) (hZ : IsClosed Z) (hZ' : IsIrreducible Z)
    (U : X.Opens) (hZU : Z ⊆ U) (g : Γ(X, U)) :
    Z ⊆ X.basicOpen g ∨ Disjoint Z (X.basicOpen g) := by
  let I := IdealSheafData.vanishingIdeal (X := X) ⟨Z, hZ⟩
  have : IsIntegral I.subscheme := isIntegral_subscheme_vanishingIdeal ⟨Z, hZ⟩ hZ'
  have rng : Set.range I.subschemeι.base = Z := by
    unfold I
    rw [IdealSheafData.range_subschemeι, IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have sub : ⊤ ≤ I.subschemeι ⁻¹ᵁ U :=
    fun y _ => hZU (rng ▸ Set.mem_range_self y)
  let b := I.subschemeι.appLE U ⊤ sub g
  have pull : I.subscheme.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen b =
      I.subschemeι ⁻¹ᵁ X.basicOpen g := by
    unfold b
    rw [toSpecΓ_preimage_basicOpen, basicOpen_appLE, top_inf_eq]
  let : Field Γ(I.subscheme, ⊤) := (isField_of_universallyClosed k (I.subschemeι ≫ t)).toField
  rw [← rng, or_iff_not_imp_left, Set.disjoint_left]
  intro missing y hy mem
  apply missing
  obtain ⟨v, rfl⟩ := hy
  rintro _ ⟨w, rfl⟩
  change w ∈ I.subschemeι ⁻¹ᵁ X.basicOpen g
  have atV : v ∈ I.subschemeι ⁻¹ᵁ X.basicOpen g := mem
  rw [← pull] at atV ⊢
  change I.subscheme.toSpecΓ w ∈ PrimeSpectrum.basicOpen b
  have : Subsingleton ↥(Spec Γ(I.subscheme, ⊤)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum Γ(I.subscheme, ⊤)))
  rw [Subsingleton.elim (I.subscheme.toSpecΓ w) (I.subscheme.toSpecΓ v)]
  exact atV

end AlgebraicGeometry.Scheme
