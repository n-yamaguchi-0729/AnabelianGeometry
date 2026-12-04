/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerSectionMaps
public import Nyll.SchemeTheory.Modules.Tensor.PullbackTensorUnitObjIsoHomAppPullbackLocalSectionUnitSection
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection

/-! # The power-trivialization coefficient commutes with scalar extension -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Scheme.Modules
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
open AlgebraicGeometry.Scheme.Modules.PullbackTensorSections

namespace EtaleFundamentalGroups.Kummer

variable {X Y : Scheme.{u}} {L : Y.Modules} {n : ℕ}

/-- The canonical power trivialization after pulling back the original
invertible module and its specified power isomorphism. -/
def pullbackPowerTrivialization (f : X ⟶ Y) (α : L.tensorPow n ≅ 𝟙_ Y.Modules) :
    ((Scheme.Modules.pullback f).obj L).tensorPow n ≅ 𝟙_ X.Modules :=
  (pullbackTensorPowIso f L n).symm ≪≫ (Scheme.Modules.pullback f).mapIso α ≪≫
    pullbackTensorUnitObjIso f

/-- A pulled-back frame has the literal base change of the old radicand,
without taking any quotient by local powers. -/
theorem powerTrivialization_radicand_pullback
    (f : X ⟶ Y) (α : L.tensorPow n ≅ 𝟙_ Y.Modules)
    {U : Y.Opens} (s : Γ(L, U)) :
    ofUnitSection (f ⁻¹ᵁ U)
        ((pullbackPowerTrivialization f α).hom.app (f ⁻¹ᵁ U)
          (tensorPowSection (pullbackLocalSection f s) n)) =
      f.app U (ofUnitSection U (α.hom.app U (tensorPowSection s n))) := by
  let e := pullbackTensorPowIso f L n
  let z := tensorPowSection s n
  have hInv : e.inv.app (f ⁻¹ᵁ U) (tensorPowSection (pullbackLocalSection f s) n) =
      pullbackLocalSection f z := by
    have h := congrArg (fun m : (Scheme.Modules.pullback f).obj (L.tensorPow n) ⟶
        (Scheme.Modules.pullback f).obj (L.tensorPow n) =>
      m.app (f ⁻¹ᵁ U) (pullbackLocalSection f z)) e.hom_inv_id
    change e.inv.app (f ⁻¹ᵁ U) (e.hom.app (f ⁻¹ᵁ U) (pullbackLocalSection f z)) =
      pullbackLocalSection f z at h
    rw [show e.hom.app (f ⁻¹ᵁ U) (pullbackLocalSection f z) =
      tensorPowSection (pullbackLocalSection f s) n from
      pullbackTensorPowIso_hom_app_pullbackLocalSection f L s n] at h
    exact h
  have hNat : ((Scheme.Modules.pullback f).map α.hom).app (f ⁻¹ᵁ U)
      (pullbackLocalSection f z) = pullbackLocalSection f (α.hom.app U z) :=
    (pullbackLocalSection_app f α.hom z).symm
  have hCompute : (pullbackPowerTrivialization f α).hom.app (f ⁻¹ᵁ U)
      (tensorPowSection (pullbackLocalSection f s) n) =
      (pullbackTensorUnitObjIso f).hom.app (f ⁻¹ᵁ U)
        (pullbackLocalSection f (α.hom.app U z)) := by
    change
      (e.inv ≫ (Scheme.Modules.pullback f).map α.hom ≫ (pullbackTensorUnitObjIso f).hom).app
        (f ⁻¹ᵁ U) (tensorPowSection (pullbackLocalSection f s) n) = _
    simp only [Hom.comp_app, CategoryTheory.comp_apply, hInv, hNat]
  rw [hCompute]
  exact congrArg (ofUnitSection (f ⁻¹ᵁ U))
    (pullbackTensorUnitObjIso_hom_app_pullbackLocalSection' f U (α.hom.app U z))

end EtaleFundamentalGroups.Kummer
