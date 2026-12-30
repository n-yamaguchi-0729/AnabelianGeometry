/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

public import Nyll.EtaleFundamentalGroups.Tame.CharacteristicPrimaryCompactification
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecializationSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps

/-! # Characteristic-primary abelian specialization through the proper family -/

@[expose] public section

noncomputable section

attribute [local instance] AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

namespace EtaleFundamentalGroups.Tame

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

/-- The geometric generic point with its original separable closure. -/
noncomputable abbrev characteristicPrimaryGenericPoint (U : Scheme) [IsIntegral U] :
    Spec (.of (SeparableClosure U.functionField)) ⟶ U :=
  U.genericExtensionMorphism (SeparableClosure U.functionField)

variable (R : Type) [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsSepClosed (IsLocalRing.ResidueField R)]
  {X : Scheme} (f : X ⟶ Spec (.of R)) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]
  {k K Ωη F : Type} [Field k] [IsAlgClosed k] [Field K] [IsSepClosed K] [CharZero K]
  [Field Ωη] [IsSepClosed Ωη] [Field F] [Algebra k F]
  (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
  (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  (η : Spec (.of K) ⟶ Spec (.of R))
  {Uη Uₛ : Scheme} [IsIntegral Uη] [IsIntegral Uₛ] [IsNormalIntegral Uₛ] [IsLocallyNoetherian Uₛ]
  [IsIntegral (pullback f η)] [IsNormalIntegral (pullback f η)]
  (jη : Uη ⟶ pullback f η) [IsOpenImmersion jη]
  (xη : Spec (.of Ωη) ⟶ Uη)
  (M : CurveModel k F) [IsNormalIntegral M.C] (eₛ : M.C ≅ pullback f s)
  (jₛ : Uₛ ⟶ M.C) [IsOpenImmersion jₛ] [QuasiCompact jₛ] [QuasiSeparated jₛ]
  (p : ℕ) [Fact p.Prime] [CharP k p]

variable (yη : Spec (.of Ωη) ⟶ pullback f η)
  (yₛ : Spec (.of (SeparableClosure Uₛ.functionField)) ⟶ pullback f s)
  (hη : xη ≫ jη = yη) (hₛ : (characteristicPrimaryGenericPoint Uₛ ≫ jₛ) ≫ eₛ.hom = yₛ)
  (t : fiber (yη ≫ pullback.fst f η) ≅ fiber (yₛ ≫ pullback.fst f s))

/-- The characteristic-primary abelian map between the actual tame fibres
is induced by the proper specialization along the chosen path. -/
noncomputable def characteristicPrimarySpecialization :
    AbelianProPQuotient p (π₁ᵗ(pullback.snd f η, jη, xη)) →ₜ*
    AbelianProPQuotient p (π₁ᵗ(M.toBase, jₛ, characteristicPrimaryGenericPoint Uₛ)) :=
  let old := ContinuousMonoidHom.ofClass
    (tameProjectionEquivOfCharZero (pullback.snd f η) jη xη).symm
  let zₛ : Spec (.of (SeparableClosure Uₛ.functionField)) ⟶ M.C :=
    characteristicPrimaryGenericPoint Uₛ ≫ jₛ
  let sp : π₁ᵉᵗ(yη) →ₜ* π₁ᵉᵗ(yₛ) :=
    properCompleteGeometricSpecializationHom R f s ι hs η yη yₛ t
  let new : π₁ᵉᵗ(yₛ) →ₜ* π₁ᵉᵗ(zₛ) := pointedFundamentalGroupHom eₛ.inv yₛ zₛ
    ((congrArg (· ≫ eₛ.inv) hₛ.symm).trans
      ((Category.assoc zₛ eₛ.hom eₛ.inv).trans
        ((congrArg (zₛ ≫ ·) eₛ.hom_inv_id).trans (Category.comp_id zₛ))))
  let toProper := pointedFundamentalGroupHom jη xη yη hη
  (ContinuousMonoidHom.ofClass
    (tameCharacteristicPrimaryCompactificationEquiv M jₛ p).symm).comp
      (AbelianProPQuotient.map p (new.comp (sp.comp (toProper.comp old))))

omit [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] in
/-- The map is a surjection onto the actual characteristic-primary abelian
quotient of the tame special fibre. -/
theorem characteristicPrimarySpecialization_surjective :
    Function.Surjective
      (characteristicPrimarySpecialization R f s ι hs η jη xη M eₛ jₛ p yη yₛ hη hₛ t) := by
  let : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let : IsLocallyNoetherian (pullback f η : Scheme) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f η)
  let old := (tameProjectionEquivOfCharZero (pullback.snd f η) jη xη).symm
  let zₛ : Spec (.of (SeparableClosure Uₛ.functionField)) ⟶ M.C :=
    characteristicPrimaryGenericPoint Uₛ ≫ jₛ
  let sp : π₁ᵉᵗ(yη) →ₜ* π₁ᵉᵗ(yₛ) :=
    properCompleteGeometricSpecializationHom R f s ι hs η yη yₛ t
  let E := tameCharacteristicPrimaryCompactificationEquiv M jₛ p
  have hpoint : yₛ ≫ eₛ.inv = zₛ :=
    (congrArg (· ≫ eₛ.inv) hₛ.symm).trans
      ((Category.assoc zₛ eₛ.hom eₛ.inv).trans
        ((congrArg (zₛ ≫ ·) eₛ.hom_inv_id).trans (Category.comp_id zₛ)))
  let new : π₁ᵉᵗ(yₛ) →ₜ* π₁ᵉᵗ(zₛ) := pointedFundamentalGroupHom eₛ.inv yₛ zₛ hpoint
  have hpull : (FiniteEtale.pullback eₛ.inv).IsEquivalence := by
    unfold AlgebraicGeometry.FiniteEtale.pullback
    infer_instance
  let : ConnectedSpace (pullback f s : Scheme) :=
    eₛ.inv.homeomorph.connectedSpace_iff.mpr inferInstance
  have hnew : Function.Surjective new :=
    (pointedFundamentalGroupHom_bijective eₛ.inv _ _ hpoint
      (fundamentalGroupHom_bijective_of_pullback_isEquivalence eₛ.inv _)).2
  have hsp : Function.Surjective sp :=
    properCompleteGeometricSpecializationHom_surjective R f s ι hs η _ _ t
  let toProper := pointedFundamentalGroupHom jη xη yη hη
  have hj : Function.Surjective toProper := by
    change Function.Surjective (pointedFundamentalGroupHom jη xη yη hη)
    subst yη
    exact fundamentalGroupHom_surjective_of_isOpenImmersion jη xη
  intro a
  obtain ⟨b, hb⟩ := AbelianProPQuotient.surjective_mk p _ (E a)
  obtain ⟨z, hz⟩ := (hnew.comp (hsp.comp (hj.comp old.surjective))) b
  refine ⟨AbelianProPQuotient.mk p _ z, E.injective ?_⟩
  change E (E.symm (AbelianProPQuotient.mk p _ (new (sp (toProper (old z)))))) = _
  rw [E.apply_symm_apply]
  exact (congrArg (AbelianProPQuotient.mk p _) hz).trans hb

end EtaleFundamentalGroups.Tame
