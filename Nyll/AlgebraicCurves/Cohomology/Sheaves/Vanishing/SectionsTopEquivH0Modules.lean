/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.DZeroModulesEqZeroIffUnique
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Cohomology.Cech.ModuleSheafH0

/-! Global sections as degree-zero cocycles of a finite affine cover. -/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.OModulePresheaf

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
  (M : V.Modules) (K : V.OrderedAffineCover)

/-- Restrict a global section to the degree-zero Čech cochain of its affine cover. -/
def toCochain : (toOModulePresheaf π M).obj ⊤ →ₗ[R] (toOModulePresheaf π M).cochain K 0 :=
  Scheme.Modules.cechAugmentationCochain π M K

theorem toCochain_apply (x : Γ(M, ⊤)) (s : K.Idx 0) :
    toCochain π M K x s = M.presheaf.map (homOfLE (le_top : K.inter s ≤ ⊤)).op x := rfl

theorem toCochain_injective : Function.Injective (toCochain π M K) := by
  intro x y hxy
  exact Scheme.Modules.cechAugmentation_injective π M K (Subtype.ext hxy)

theorem exists_toCochain_eq
    (c : (toOModulePresheaf π M).cochain K 0) (hc : c ∈ (toOModulePresheaf π M).H0 K) :
    ∃ x : Γ(M, ⊤), toCochain π M K x = c := by
  obtain ⟨x, hx⟩ := Scheme.Modules.cechAugmentation_surjective π M K ⟨c, hc⟩
  exact ⟨x, congrArg Subtype.val hx⟩

/-- The canonical identification of global sections with Čech cohomology in degree zero. -/
noncomputable def sectionsEquivH0 :
    (toOModulePresheaf π M).obj ⊤ ≃ₗ[R] (toOModulePresheaf π M).H0 K :=
  Scheme.Modules.globalSectionsCechH0Equiv π M K

theorem coe_sectionsEquivH0 (x : Γ(M, ⊤)) :
    ((sectionsEquivH0 π M K x : (toOModulePresheaf π M).H0 K) :
      (toOModulePresheaf π M).cochain K 0) =
      toCochain π M K x := rfl

theorem nonempty_sections_top_equiv_H0_ofModules :
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom π M ⊤
    Nonempty (Γ(M, ⊤) ≃ₗ[R] (toOModulePresheaf π M).H0 K) :=
  ⟨sectionsEquivH0 π M K⟩

end AlgebraicGeometry.OModulePresheaf
