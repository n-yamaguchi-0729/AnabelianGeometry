/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.GenericFiber.Connected
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.SchemeTheory.Normalization.FiniteSeparable
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FiniteEtaleCover

/-!
# Integral connected finite-etale covers

The Stacks connected-cover theorem applies directly to the structure
morphism once the affine normality assumption is expressed on stalks.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry

namespace EtaleFundamentalGroups

universe u

/-- A categorically connected finite-etale cover of a normal integral scheme
has integral source.  No finite-type or arithmetic-base hypothesis is used. -/
theorem isIntegral_left_of_isConnected_finiteEtale
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    (Y : FiniteEtale X) [IsConnected Y] : IsIntegral Y.left := by
  have : IsNormal X := IsNormalIntegral.isNormal X
  have : ConnectedSpace Y.left := FiniteEtale.connectedSpace_left_of_isConnected Y
  let f : Y.left ⟶ X := Y.hom
  have : IsFiniteEtale f := Y.prop
  exact isIntegral_of_finite_etale_connected f

/-- The source of a finite-etale cover of a locally Noetherian scheme is
locally Noetherian. -/
theorem isLocallyNoetherian_left_finiteEtale
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (Y : FiniteEtale X) : IsLocallyNoetherian Y.left :=
  @LocallyOfFiniteType.isLocallyNoetherian Y.left X Y.hom
    (((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType Y.hom).mp
      Y.prop.toIsFinite).2)
    (inferInstance : IsLocallyNoetherian X)

/-- A categorically connected finite-etale cover of a normal integral
scheme has normal integral source. -/
theorem isNormalIntegral_left_of_isConnected_finiteEtale
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    (Y : FiniteEtale X) [IsConnected Y] :
    let : IsIntegral Y.left :=
      isIntegral_left_of_isConnected_finiteEtale Y
    IsNormalIntegral Y.left := by
  intro hIntegral
  have : IsNormal X := IsNormalIntegral.isNormal X
  let f : Y.left ⟶ X := Y.hom
  have : IsFiniteEtale f := Y.prop
  exact IsNormalIntegral.of_stalks Y.left (isNormal_of_etale f).stalk_normal

/-- Pullback along a nonempty open immersion preserves categorical
connectedness for finite-etale covers of a normal integral
scheme. -/
theorem pullback_obj_isConnected_of_isOpenImmersion
    {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U]
    (Y : FiniteEtale X) [IsConnected Y] :
    IsConnected ((FiniteEtale.pullback j).obj Y) := by
  let : IsIntegral U := isIntegral_of_isOpenImmersion j
  let : ConnectedSpace X := inferInstance
  let : ConnectedSpace U := inferInstance
  let : IsIntegral Y.left :=
    isIntegral_left_of_isConnected_finiteEtale Y
  let P : FiniteEtale U := (FiniteEtale.pullback j).obj Y
  let : Nonempty P.left :=
    FiniteEtale.pullback_obj_nonempty j Y
  let iP : P.left ⟶ Y.left :=
    pullback.fst Y.hom j
  have hiP : IsOpenImmersion iP := by
    dsimp only [iP]
    exact MorphismProperty.pullback_fst Y.hom j
      (show IsOpenImmersion j from inferInstance)
  let : IsOpenImmersion iP := hiP
  let : IsIntegral P.left := by
    exact isIntegral_of_isOpenImmersion iP
  let : ConnectedSpace P.left := inferInstance
  exact FiniteEtale.isConnected_of_connectedSpace_left P

end EtaleFundamentalGroups
