module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationActionComparison

/-! # The peripheral images in two charts of the same function field -/

public section

noncomputable section

open SchemeTheory
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

attribute [local instance] normalizationCommAlgGaloisAction

universe u v

/-- An isomorphism of function-field charts compares both peripheral images
at the same normalization prime, using the literal scalar restriction. -/
theorem fieldChart_normalizationPeripheral_images
    (A B : Type v) (F L Ω : Type u)
    [CommRing A] [CommRing B] [Field F] [Field L] [Field Ω]
    [Algebra A B] [Algebra A Ω] [Algebra B Ω]
    [IsScalarTower A B Ω] [Algebra.IsIntegral A B]
    [Algebra A F] [IsFractionRing A F] [Algebra B L] [IsFractionRing B L]
    [Algebra F L] [Algebra F Ω] [Algebra L Ω]
    [IsScalarTower F L Ω] [IsScalarTower A F Ω] [IsScalarTower B L Ω]
    [Algebra.IsAlgebraic F Ω] [Algebra.IsAlgebraic L Ω]
    (hFL : Function.Surjective (algebraMap F L))
    (Q : Ideal (normalizationCommAlgCat A Ω))
    {G : Type*} [Group G] (mF : Gal(Ω/F) →* G) (mL : Gal(Ω/L) →* G)
    (hm : mF.comp (AlgEquiv.restrictScalarsHom F) = mL) :
    let e := normalizationIntegralBaseNativeRingEquiv A B Ω
    let R : Ideal (normalizationCommAlgCat B Ω) := Q.comap e.toRingHom
    ((Q.inertia Gal(Ω/F)).map mF = (R.inertia Gal(Ω/L)).map mL) ∧
    ((MulAction.stabilizer Gal(Ω/F) Q).map mF =
      (MulAction.stabilizer Gal(Ω/L) R).map mL) := by
  intro e R
  let r : Gal(Ω/L) →* Gal(Ω/F) := AlgEquiv.restrictScalarsHom F
  let E := AlgEquiv.extendScalarsHomOfSurjective (A := Ω) hFL
  have hr : Function.Surjective r := E.symm.surjective
  have hI : (Q.inertia Gal(Ω/F)).comap r = R.inertia Gal(Ω/L) :=
    normalizationCommAlg_integralBase_inertia_comap (F := F) (L := L) Q
  have hD : (MulAction.stabilizer Gal(Ω/F) Q).comap r =
      MulAction.stabilizer Gal(Ω/L) R := by
    ext σ
    exact (normalizationIntegralBase_decomposition_iff A B Ω F L Q σ).symm
  have h (H : Subgroup Gal(Ω/F)) : H.map mF = (H.comap r).map mL := by
    rw [← hm, ← Subgroup.map_map, Subgroup.map_comap_eq_self_of_surjective hr]
  exact ⟨(h _).trans (congrArg (fun S => S.map mL) hI),
    (h _).trans (congrArg (fun S => S.map mL) hD)⟩

end EtaleFundamentalGroups.Inertia
