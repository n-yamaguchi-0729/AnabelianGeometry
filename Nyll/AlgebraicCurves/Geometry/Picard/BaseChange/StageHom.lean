/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.CategoryTheory.OverPullbackLeft

/-! # Affine changes of parameter and their inverse images -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace AlgebraicGeometry.RelPicard.LFP

open Scheme.TwoAffineOpenCover

variable (R : Type u) [CommRing R] {A₀ A' : Type u} [CommRing A₀] [CommRing A']
  [Algebra R A₀] [Algebra R A']

/-- The transition morphism on affine schemes over the base. -/
noncomputable def stageHom (f : A₀ →ₐ[R] A') :
    SchemeHomOver (specMap R A') (specMap R A₀) :=
  ⟨Spec.map (CommRingCat.ofHom f.toRingHom), by
    unfold specMap
    erw [← Spec.map_comp, ← CommRingCat.ofHom_comp, f.comp_algebraMap]⟩

@[simp] theorem stageHom_val (f : A₀ →ₐ[R] A') :
    (stageHom R f).val = Spec.map (CommRingCat.ofHom f.toRingHom) := rfl

end AlgebraicGeometry.RelPicard.LFP

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover)
    (c : C ⟶ Spec (.of R))
    {A₀ A' : Type u} [CommRing A₀] [CommRing A'] [Algebra R A₀] [Algebra R A']
    (ψ : SchemeHomOver (specMap R A') (specMap R A₀))

theorem baseChangeSnd_fst :
    RelPicard.baseChangeSnd c ψ ≫ Limits.pullback.fst c (specMap R A₀) =
      Limits.pullback.fst c (specMap R A') :=
  Over.w ((Over.pullbackLeft c).map (schemeHomOverToOverHom ψ))

theorem baseChangeSnd_preimage (V : C.Opens) :
    RelPicard.baseChangeSnd c ψ ⁻¹ᵁ ((Limits.pullback.fst c (specMap R A₀)) ⁻¹ᵁ V) =
      (Limits.pullback.fst c (specMap R A')) ⁻¹ᵁ V :=
  by rw [← Scheme.Hom.comp_preimage, baseChangeSnd_fst]

theorem baseChangeSnd_preimage_U0 :
    RelPicard.baseChangeSnd c ψ ⁻¹ᵁ (𝒱.pullback c A₀).U0 = (𝒱.pullback c A').U0 :=
  baseChangeSnd_preimage c ψ 𝒱.U0

theorem baseChangeSnd_preimage_U1 :
    RelPicard.baseChangeSnd c ψ ⁻¹ᵁ (𝒱.pullback c A₀).U1 = (𝒱.pullback c A').U1 :=
  baseChangeSnd_preimage c ψ 𝒱.U1

theorem baseChangeSnd_preimage_inf :
    RelPicard.baseChangeSnd c ψ ⁻¹ᵁ ((𝒱.pullback c A₀).U0 ⊓ (𝒱.pullback c A₀).U1) =
      (𝒱.pullback c A').U0 ⊓ (𝒱.pullback c A').U1 :=
  baseChangeSnd_preimage c ψ (𝒱.U0 ⊓ 𝒱.U1)

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
