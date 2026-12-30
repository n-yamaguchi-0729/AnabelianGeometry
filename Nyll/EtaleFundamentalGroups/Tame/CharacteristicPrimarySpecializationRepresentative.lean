/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Tame.CharacteristicPrimarySpecialization

/-! # Characteristic-primary specialization on original representatives -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

namespace EtaleFundamentalGroups.Tame

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

variable (R : Type) [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsSepClosed (IsLocalRing.ResidueField R)]
  {X : Scheme} (f : X ⟶ Spec (.of R)) [IsProper f] [SmoothOfRelativeDimension 1 f]
  {k K Ωη F : Type} [Field k] [IsAlgClosed k] [Field K] [CharZero K]
  [Field Ωη] [IsSepClosed Ωη] [Field F] [Algebra k F]
  (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
  (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  (η : Spec (.of K) ⟶ Spec (.of R))
  {Uη Uₛ : Scheme} [IsIntegral Uη] [IsIntegral Uₛ] [IsNormalIntegral Uₛ] [IsLocallyNoetherian Uₛ]
  [IsIntegral (pullback f η)]
  (jη : Uη ⟶ pullback f η) [IsOpenImmersion jη]
  (xη : Spec (.of Ωη) ⟶ Uη)
  (M : CurveModel k F) [IsNormalIntegral M.C] (eₛ : M.C ≅ pullback f s)
  (jₛ : Uₛ ⟶ M.C) [IsOpenImmersion jₛ] [QuasiCompact jₛ] [QuasiSeparated jₛ]
  (p : ℕ) [Fact p.Prime] [CharP k p]

variable (yη : Spec (.of Ωη) ⟶ pullback f η)
  (yₛ : Spec (.of (SeparableClosure Uₛ.functionField)) ⟶ pullback f s)
  (hη : xη ≫ jη = yη) (hₛ : (characteristicPrimaryGenericPoint Uₛ ≫ jₛ) ≫ eₛ.hom = yₛ)
  (t : fiber (yη ≫ pullback.fst f η) ≅ fiber (yₛ ≫ pullback.fst f s))

omit [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] in
/-- Evaluate the native characteristic-primary comparison on original
generic étale representatives. -/
theorem characteristicPrimarySpecialization_apply_projection
    (v : π₁ᵉᵗ(xη)) :
    let zₛ := characteristicPrimaryGenericPoint Uₛ ≫ jₛ
    let hback : yₛ ≫ eₛ.inv = zₛ :=
      (congrArg (· ≫ eₛ.inv) hₛ.symm).trans
        ((Category.assoc zₛ eₛ.hom eₛ.inv).trans
          ((congrArg (zₛ ≫ ·) eₛ.hom_inv_id).trans (Category.comp_id zₛ)))
    let new := pointedFundamentalGroupHom eₛ.inv yₛ zₛ hback
    let sp := properCompleteGeometricSpecializationHom R f s ι hs η yη yₛ t
    characteristicPrimarySpecialization R f s ι hs η jη xη M eₛ jₛ p yη yₛ hη hₛ t
        (AbelianProPQuotient.mk p _ (tameProjection (pullback.snd f η) jη xη v)) =
      (tameCharacteristicPrimaryCompactificationEquiv M jₛ p).symm
        (AbelianProPQuotient.mk p (π₁ᵉᵗ(zₛ))
          (new (sp (pointedFundamentalGroupHom jη xη yη hη v)))) := by
  intro zₛ hback new sp
  let e := tameProjectionEquivOfCharZero (pullback.snd f η) jη xη
  let eqv := tameCharacteristicPrimaryCompactificationEquiv M jₛ p
  change eqv.symm (AbelianProPQuotient.mk p _
      (new (sp (pointedFundamentalGroupHom jη xη yη hη (e.symm (e v)))))) = _
  rw [e.symm_apply_apply]

end EtaleFundamentalGroups.Tame
