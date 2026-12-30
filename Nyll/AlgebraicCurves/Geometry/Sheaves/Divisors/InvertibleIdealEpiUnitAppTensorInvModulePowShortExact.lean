/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.ShortExactKerModuleTensor
public import Nyll.SchemeTheory.Modules.Tensor.PullbackTensorUnitObjIsoHomAppPullbackLocalSectionUnitSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulInvModuleIsoTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor

/-! # The restriction map on a line with prescribed poles -/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Functor.OplaxMonoidal

namespace AlgebraicGeometry.Scheme

variable {X Z : Scheme.{u}}

namespace Modules

open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
open AlgebraicGeometry.Scheme.Modules.PullbackTensorSections

private theorem structureMate (i : Z ⟶ X) :
    (Modules.pullback i).map i.unitToPushforwardUnit ≫
      (pullbackPushforwardAdjunction i).counit.app (𝟙_ Z.Modules) = η (Modules.pullback i) := by
  apply pullback_hom_ext
  intro U t
  change (((pullbackPushforwardAdjunction i).homEquiv _ _).symm i.unitToPushforwardUnit).app
    (i ⁻¹ᵁ U) (pullbackLocalSection i t) = (pullbackTensorUnitObjIso i).hom.app
    (i ⁻¹ᵁ U) (pullbackLocalSection i t)
  erw [homEquiv_symm_app_pullbackLocalSection]
  exact (pullbackTensorUnitObjIso_hom_app_pullbackLocalSection' i U t).symm

theorem restriction_square (i : Z ⟶ X) (F : X.Modules) :
    (ρ_ F).hom ≫ (pullbackPushforwardAdjunction i).unit.app F =
      (F ◁ i.unitToPushforwardUnit) ≫ (β_ _ _).hom ≫ projectionMorphism i F := by
  let u : 𝟙_ X.Modules ⟶ (Modules.pushforward i).obj (𝟙_ Z.Modules) := i.unitToPushforwardUnit
  have left : (u ▷ F) ≫ projectionMorphism i F =
      (λ_ F).hom ≫ (pullbackPushforwardAdjunction i).unit.app F := by
    rw [projectionMorphism_def, ← Adjunction.homEquiv_id,
      ← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
    congr 1
    erw [projectionMorphismMate_def, Functor.Monoidal.μIso_inv,
      ← δ_natural_left_assoc, ← comp_whiskerRight_assoc, structureMate,
      left_unitality_hom, Category.comp_id]
  erw [BraidedCategory.braiding_naturality_right_assoc, left, braiding_leftUnitor_assoc]

end Modules

namespace IdealSheafData

/-- Describe the kernel in any chosen coordinates without changing the quotient map. -/
theorem restriction_exact (I : X.IdealSheafData) {m : ℕ} {F K : X.Modules}
    (h : Modules.IsLocallyFreeOfRank m F) (e : K ≅ F ⊗ I.module) :
    ∃ w : (e.hom ≫ (F ◁ I.moduleι) ≫ (ρ_ F).hom) ≫
        (Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app F = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  let S := I.structureSequence.map (tensorLeft F)
  let q := (β_ F _) ≪≫ Modules.projectionIsoOfLocallyFree I.subschemeι F h
  have sq : (ρ_ F).hom ≫ (Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app F =
      S.g ≫ q.hom := Modules.restriction_square I.subschemeι F
  have w : (e.hom ≫ (F ◁ I.moduleι) ≫ (ρ_ F).hom) ≫
      (Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app F = 0 := by
    change (e.hom ≫ S.f ≫ _) ≫ _ = 0
    erw [Category.assoc, Category.assoc S.f, sq, S.zero_assoc, zero_comp, comp_zero]
  refine ⟨w, ShortComplex.shortExact_of_iso ?_ (h.tensorLeft_exact _ I.structureSequence_exact)⟩
  refine ShortComplex.isoMk e.symm (ρ_ F) q ?_ sq
  exact Iso.inv_hom_id_assoc e _

namespace IsInvertible

theorem epi_unit_app_tensor_invModule_pow_and_exists_shortExact
    {X : Scheme.{u}} (𝓘 : X.IdealSheafData) (h𝓘 : 𝓘.IsInvertible)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (r n d : ℕ) (hd : d + n = r) :
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction ((𝓘 ^ n).subschemeι)).unit.app (L ⊗ (𝓘 ^
        r).invModule)) ∧
      ∃ (ι : L ⊗ (𝓘 ^ d).invModule ⟶ L ⊗ (𝓘 ^ r).invModule)
        (w : ι ≫ (Scheme.Modules.pullbackPushforwardAdjunction ((𝓘 ^ n).subschemeι)).unit.app
          (L ⊗ (𝓘 ^ r).invModule) = 0),
        (ShortComplex.mk ι _ w).ShortExact := by
  subst r
  obtain ⟨pair⟩ := (h𝓘.pow n).isInvertible_module.dual.2
  obtain ⟨split⟩ := (h𝓘.pow d).nonempty_mul_invModule_iso_tensor (h𝓘.pow n)
  let D := (𝓘 ^ d).invModule
  let N := (𝓘 ^ n).module
  let R := (𝓘 ^ (d + n)).invModule
  let factor : R ≅ D ⊗ (𝓘 ^ n).invModule :=
    (eqToIso (congrArg IdealSheafData.invModule (pow_add 𝓘 d n))) ≪≫ split
  let insert : D ≅ R ⊗ N :=
    (ρ_ D).symm ≪≫ whiskerLeftIso D (pair.symm ≪≫ β_ _ _) ≪≫
      (α_ D _ N).symm ≪≫ whiskerRightIso factor.symm N
  have free := (Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mpr
    (hL.tensor (h𝓘.pow (d + n)).isInvertible_invModule)
  obtain ⟨w, seq⟩ := (𝓘 ^ n).restriction_exact free
    (whiskerLeftIso L insert ≪≫ (α_ L R N).symm)
  exact ⟨seq.epi_g, _, w, seq⟩

end IsInvertible
end IdealSheafData
end AlgebraicGeometry.Scheme
