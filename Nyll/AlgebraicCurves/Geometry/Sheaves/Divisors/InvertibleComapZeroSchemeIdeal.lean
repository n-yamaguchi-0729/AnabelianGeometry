/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleCoeffIdealLeIdealZeroSchemeIdealEq
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackUnitIsoHomAppPullbackLocalSectionToUnitSection
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization
import Mathlib.CategoryTheory.HomCongr
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.ZeroSchemeIdealCompEq
import StacksFrontier.AlgebraicGeometry.ModulePullbackPseudofunctor.Basic

/-! # Testing the inverse image of a zero scheme by vanishing -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal.ZeroSchemeBC

theorem pullbackSection_app {X Y : Scheme.{u}} (f : Y ⟶ X) {M : X.Modules}
    (s : 𝟙_ X.Modules ⟶ M) (U : X.Opens) :
    sectionAt (pullbackUnitHom f s) (f ⁻¹ᵁ U) = pullbackLocalSection f (sectionAt s U) := by
  have a := pullbackUnitIso_inv_app_image f U 1
  rw [map_one] at a
  change ((Scheme.Modules.pullback f).map s).app (f ⁻¹ᵁ U)
    ((pullbackUnitIso f).inv.app (f ⁻¹ᵁ U) (toUnitSection _ 1)) =
      pullbackLocalSection f (s.app U (toUnitSection _ 1))
  rw [a, pullbackLocalSection_app]

end Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal.ZeroSchemeBC
end AlgebraicCurves.Geometry.Sheaves.Proofs

namespace AlgebraicGeometry.Scheme.Modules

open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal.ZeroSchemeBC

section

variable {X Y Z : Scheme.{u}} {M : X.Modules}

private theorem unitHom_zero_iff (f : Y ⟶ X) (s : 𝟙_ X.Modules ⟶ M) :
    pullbackUnitHom f s = 0 ↔ (Modules.pullback f).map s = 0 := by
  constructor
  · intro e
    apply (cancel_epi (pullbackUnitIso f).inv).mp
    erw [Limits.comp_zero]
    exact e
  · intro e
    erw [pullbackUnitHom_def, e, Limits.comp_zero]
    rfl

theorem IsInvertible.zeroIdeal_le_ker_iff (hM : IsInvertible M) (f : Y ⟶ X)
    (s : 𝟙_ X.Modules ⟶ M) :
    zeroSchemeIdeal s ≤ f.ker ↔ (Modules.pullback f).map s = 0 := by
  have := hM.stacksLine
  have val : pullbackGlobalSections f M (sectionAt s ⊤) =
      sectionAt (pullbackUnitHom f s) ⊤ := by
    let j := homOfLE (show (⊤ : Y.Opens) ≤ f ⁻¹ᵁ (⊤ : X.Opens) from le_rfl)
    exact (congrArg (((Modules.pullback f).obj M).presheaf.map j.op)
      (pullbackSection_app f s ⊤).symm).trans (sectionAt_res _ j)
  rw [hM.zeroIdealComparison, ← factorsThrough_ideal_iff_ideal_le_ker,
    ← pullbackSection_eq_zero_iff_factorsThrough_zeroScheme, val, ← unitHom_zero_iff]
  let E := (unitHomEquivTop ((Modules.pullback f).obj M)).symm
  have hz : E 0 = 0 := by
    change (Hom.app (0 : 𝟙_ Y.Modules ⟶ _) ⊤) (1 : Γ(Y, ⊤)) = 0
    rw [Hom.zero_app]; rfl
  change E (pullbackUnitHom f s) = 0 ↔ _
  erw [← hz, E.injective.eq_iff]
  rfl

private theorem composite_zero (g : Z ⟶ Y) (f : Y ⟶ X) (s : 𝟙_ X.Modules ⟶ M) :
    (Modules.pullback (g ≫ f)).map s = 0 ↔
      (Modules.pullback g).map (pullbackUnitHom f s) = 0 := by
  let e := pullbackComp g f
  have eq : (Modules.pullback g).map (pullbackUnitHom f s) ≫ e.hom.app M =
      ((Modules.pullback g).map (pullbackUnitIso f).inv ≫ e.hom.app _) ≫
        (Modules.pullback (g ≫ f)).map s := by
    erw [pullbackUnitHom_def, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (e.hom.naturality s)
  constructor
  · intro h
    apply (cancel_mono (e.hom.app M)).mp
    erw [eq, h, Limits.comp_zero, Limits.zero_comp]
    rfl
  · intro h
    apply (cancel_epi (e.hom.app (𝟙_ X.Modules))).mp
    apply (cancel_epi ((Modules.pullback g).map (pullbackUnitIso f).inv)).mp
    erw [← Category.assoc, ← eq, h, Limits.zero_comp, Limits.comp_zero]
    rfl

theorem IsInvertible.comap_zeroSchemeIdeal (F : Y ⟶ X) (hM : IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ M) :
    (zeroSchemeIdeal s).comap F = zeroSchemeIdeal (pullbackUnitHom F s) := by
  have bound (J : Y.IdealSheafData) : (zeroSchemeIdeal s).comap F ≤ J ↔
      zeroSchemeIdeal (pullbackUnitHom F s) ≤ J := by
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
    change zeroSchemeIdeal s ≤ (J.subschemeι ≫ F).ker ↔ _
    rw [hM.zeroIdeal_le_ker_iff, composite_zero,
      ← (hM.pullback F).zeroIdeal_le_ker_iff, J.ker_subschemeι]
  exact le_antisymm ((bound _).mpr le_rfl) ((bound _).mp le_rfl)

end

/-- Pulling back a section takes its zero-scheme support to the inverse image. -/
theorem IsInvertible.support_zeroSchemeIdeal_pullback {X X' : Scheme.{u}} (F : X' ⟶ X)
    {M : X.Modules} (hM : IsInvertible M) (s : 𝟙_ X.Modules ⟶ M) :
    ((zeroSchemeIdeal (pullbackUnitHom F s)).support : Set X') =
      F.base ⁻¹' ((zeroSchemeIdeal s).support : Set X) := by
  rw [← hM.comap_zeroSchemeIdeal F, Scheme.IdealSheafData.support_comap]
  rfl

/-- A support bound for all nonzero sections is invariant under transport by an isomorphism. -/
theorem forall_zeroSchemeSupport_subset_iff_of_isIso {X X' : Scheme.{u}}
    (F : X' ⟶ X) [IsIso F] {M : X.Modules} (hM : IsInvertible M)
    {M' : X'.Modules} (j : M' ≅ (pullback F).obj M) (V : Set X) :
    (∀ s' : 𝟙_ X'.Modules ⟶ M', s' ≠ 0 →
      ((zeroSchemeIdeal s').support : Set X') ⊆ F.base ⁻¹' V) ↔
    (∀ s : 𝟙_ X.Modules ⟶ M, s ≠ 0 → ((zeroSchemeIdeal s).support : Set X) ⊆ V) := by
  let E := Stacks.RingedSpace.modulePullbackEquivalence F.toLRSHom.toShHom
  let e : (𝟙_ X.Modules ⟶ M) ≃ (𝟙_ X'.Modules ⟶ M') :=
    E.fullyFaithfulFunctor.homEquiv.trans ((pullbackUnitIso F).homCongr j.symm)
  have he (s : 𝟙_ X.Modules ⟶ M) : e s = pullbackUnitHom F s ≫ j.inv := by
    simp only [e, pullbackUnitHom_def]
    rfl
  have h0 : e 0 = 0 := by
    rw [he, pullbackUnitHom_def]
    erw [Functor.map_zero, Limits.comp_zero, Limits.zero_comp]
  have hne (s : 𝟙_ X.Modules ⟶ M) : e s ≠ 0 ↔ s ≠ 0 := by
    rw [← h0]
    exact e.injective.ne_iff
  have hs (s : 𝟙_ X.Modules ⟶ M) :
      ((zeroSchemeIdeal (e s)).support : Set X') =
        F.base ⁻¹' ((zeroSchemeIdeal s).support : Set X) := by
    rw [he, zeroSchemeIdeal_comp_eq_of_isIso, hM.support_zeroSchemeIdeal_pullback]
  constructor
  · intro h s hnonzero
    have hsubset := h (e s) ((hne s).2 hnonzero)
    rw [hs] at hsubset
    exact F.homeomorph.surjective.preimage_subset_preimage_iff.mp hsubset
  · intro h s' hnonzero
    obtain ⟨s, rfl⟩ := e.surjective s'
    rw [hs]
    exact Set.preimage_mono (h s ((hne s).1 hnonzero))

end AlgebraicGeometry.Scheme.Modules
