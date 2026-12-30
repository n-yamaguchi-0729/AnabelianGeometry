/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.RegularLocal.RegularLocalDomain
public import Nyll.SchemeTheory.Divisors.CartierEtale
public import Nyll.SchemeTheory.Divisors.ConnectedComplement
public import Nyll.SchemeTheory.Divisors.EtaleRegularity
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenImmersionPullbackModel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective

/-!
# Connectedness across a regular Cartier boundary

Regularity is required only along the boundary.  Applying connectedness of
Cartier complements to each connected finite étale cover proves the
surjectivity assertion of Lemma 1.1 by the connected-object criterion.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

variable {X : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]

/-- Removing a Cartier boundary with regular ambient stalks preserves connectedness. -/
theorem boundaryComplement_connectedSpace
    (D : X.EffectiveCartierDivisor) (hreg : D.IsAmbientRegularAlongSupport) :
    ConnectedSpace D.val.supportComplement := by
  apply D.connectedSpace_supportComplement_of_domain_stalks
  intro x hx
  let : IsRegularLocalRing (X.presheaf.stalk x) := hreg x hx
  exact IsRegularLocalRing.isDomain (X.presheaf.stalk x)

/-- Connected finite étale covers remain connected on the boundary complement. -/
theorem boundaryComplement_pullback_isConnected
    (D : X.EffectiveCartierDivisor) (hreg : D.IsAmbientRegularAlongSupport)
    [ConnectedSpace D.val.supportComplement]
    (W : FiniteEtale X) [IsConnected W] :
    IsConnected ((pullback D.val.supportComplement.ι).obj W) := by
  let : ConnectedSpace W.left := connectedSpace_left_of_isConnected W
  let f : W.left ⟶ X := W.hom
  let : IsFiniteEtale f := W.prop
  let : IsLocallyNoetherian W.left :=
    LocallyOfFiniteType.isLocallyNoetherian f
  let D' : W.left.EffectiveCartierDivisor := D.comapFiniteEtale W
  have hreg' : D'.IsAmbientRegularAlongSupport :=
    Scheme.IdealSheafData.IsAmbientRegularAlongSupport.comap_of_etale D.val W.hom hreg
  let : ConnectedSpace D'.val.supportComplement := boundaryComplement_connectedSpace D' hreg'
  let e : ((pullback D.val.supportComplement.ι).obj W).left ≅ D'.val.supportComplement :=
    pullbackSupportComplementIso D.val W
  let : ConnectedSpace ((pullback D.val.supportComplement.ι).obj W).left :=
    e.hom.homeomorph.connectedSpace_iff.mpr inferInstance
  exact isConnected_of_connectedSpace_left ((pullback D.val.supportComplement.ι).obj W)

/-- The morphism on fundamental groups in Lemma 1.1 is surjective. -/
theorem boundaryComplement_fundamentalGroupHom_surjective
    (D : X.EffectiveCartierDivisor) (hreg : D.IsAmbientRegularAlongSupport)
    [ConnectedSpace D.val.supportComplement]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (point : Spec (.of Ω) ⟶ D.val.supportComplement) :
    Function.Surjective (fundamentalGroupHom D.val.supportComplement.ι point) := by
  let j : (D.val.supportComplement : Scheme) ⟶ X := D.val.supportComplement.ι
  change Function.Surjective (autHomOfCompIso (pullback j) (pullbackFiberIso j point))
  apply ((autHomOfCompIso_surjective_tfae (fiber (point ≫ j)) (fiber point)
    (pullback j) (pullbackFiberIso j point)).out 3 1).mp
  intro W hW
  let : IsConnected W := hW
  exact boundaryComplement_pullback_isConnected D hreg W

end AlgebraicGeometry.FiniteEtale
