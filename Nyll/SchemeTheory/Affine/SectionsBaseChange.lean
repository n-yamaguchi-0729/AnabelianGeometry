/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra

/-! # Base change of the section algebra of an affine open -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- For a pullback along `Spec B ⟶ Spec A`, the preimage of an affine open is affine
and its section algebra is the pushout over the original base ring `A`. -/
theorem Scheme.Hom.isAffineOpen_preimage_and_isPushout_of_isPullback
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : IsPullback φ gX gY (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (U : Y.Opens) (hU : IsAffineOpen U) :
    IsAffineOpen (φ ⁻¹ᵁ U) ∧
      let := gY.sectionsAlgebra U
      let := gX.sectionsAlgebra (φ ⁻¹ᵁ U)
      let : Algebra Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) := (φ.appLE U (φ ⁻¹ᵁ U) le_rfl).hom.toAlgebra
      ∀ [Algebra A Γ(X, φ ⁻¹ᵁ U)] [IsScalarTower A B Γ(X, φ ⁻¹ᵁ U)]
        [IsScalarTower A Γ(Y, U) Γ(X, φ ⁻¹ᵁ U)],
        Algebra.IsPushout A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let V := φ ⁻¹ᵁ U
  have hA := isAffineOpen_top (Spec (CommRingCat.of A))
  have hB := isAffineOpen_top (Spec (CommRingCat.of B))
  have hV : V = φ ⁻¹ᵁ U ⊓ gX ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of B)).Opens) := by
    rw [Scheme.Hom.preimage_top, inf_top_eq]
  refine ⟨IsAffineOpen.inf_preimage_of_isPullback hφ hA hU le_top hB le_top hV, ?_⟩
  intro sourceAlgebra targetAlgebra sectionAlgebra baseAlgebra sourceTower targetTower
  have hPush := (AlgebraicGeometry.isPushout_appLE_of_isPullback
    hφ hA hU le_top hB le_top hV).flip
  refine (CommRingCat.isPushout_iff_isPushout (R := A) (S := Γ(Y, U)) (R' := B)
    (S' := Γ(X, V))).mp ?_
  refine hPush.of_iso' (Scheme.ΓSpecIso (CommRingCat.of A)).symm
    (Scheme.ΓSpecIso (CommRingCat.of B)).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · have hb : b.appLE ⊤ ⊤ (le_top.trans b.preimage_top.ge) = b.appTop :=
      b.appLE_eq_app
    exact (congrArg ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ ·) hb).trans
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A B))).symm
  · exact (Category.comp_id _).symm
  · exact (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

end AlgebraicGeometry
