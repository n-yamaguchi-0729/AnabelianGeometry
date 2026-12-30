/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.KrullDimension.Basic

public import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
public import StacksFrontier.AlgebraicGeometry.Scheme.SpecStalkHeight

/-!
# Local rings along flat preimmersions

Apply the flat preimmersion criterion both to spectra of localizations
and to the map from a local scheme. Dimensions can then be read on the
source before identifying its local rings with explicit localizations.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

private theorem dimension_at_image {Y X : Scheme.{u}} (f : Y ⟶ X) (y : Y)
    [IsIso (f.stalkMap y)] :
    ringKrullDim (X.presheaf.stalk (f y)) = ringKrullDim (Y.presheaf.stalk y) :=
  ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv

/-- The stalk map of `Spec S ⟶ Spec R` is an isomorphism when `S` is a
localization of `R`, independently of the chosen localization model. -/
theorem isIso_stalkMap_SpecMap_of_isLocalization
    {R S : CommRingCat.{u}} (M : Submonoid R)
    [Algebra R S] [IsLocalization M S]
    (x : PrimeSpectrum S) :
    IsIso ((Spec.map (CommRingCat.ofHom (algebraMap R S))).stalkMap x) := by
  let l := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have : Flat l := by
    apply Flat.SpecMap_iff.mpr
    change (algebraMap R S).Flat
    rw [RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat S M
  have : IsPreimmersion l := IsPreimmersion.of_isLocalization M
  exact isIso_stalkMap_of_flat_isPreimmersion l x

/-- Every stalk map of the canonical morphism `Spec 𝒪_{X,x} ⟶ X` is an
isomorphism.  Equivalently, the local ring at a generalization of `x` is the
corresponding prime localization of `𝒪_{X,x}`. -/
theorem Scheme.isIso_fromSpecStalk_stalkMap
    (X : Scheme.{u}) (x : X) (p : PrimeSpectrum (X.presheaf.stalk x)) :
    IsIso ((X.fromSpecStalk x).stalkMap p) := by
  have := flat_fromSpecStalk X x
  exact isIso_stalkMap_of_flat_isPreimmersion (X.fromSpecStalk x) p

/-- Every stalk map of the canonical morphism from the spectrum of a stalk,
computed inside a chosen affine neighbourhood, is an isomorphism. -/
theorem IsAffineOpen.isIso_fromSpecStalk_stalkMap
    {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) (p : PrimeSpectrum (X.presheaf.stalk x)) :
    IsIso ((hU.fromSpecStalk hx).stalkMap p) := by
  rw [hU.fromSpecStalk_eq_fromSpecStalk hx]
  exact X.isIso_fromSpecStalk_stalkMap x p

/-- The local ring at the image of a prime of `𝒪_{X,x}` is canonically
isomorphic to the localization of `𝒪_{X,x}` at that prime. -/
noncomputable def Scheme.stalkFromSpecStalkEquivLocalization
    (X : Scheme.{u}) (x : X) (p : PrimeSpectrum (X.presheaf.stalk x)) :
    X.presheaf.stalk (X.fromSpecStalk x p) ≃+*
      Localization.AtPrime p.asIdeal := by
  have : IsIso ((X.fromSpecStalk x).stalkMap p) := X.isIso_fromSpecStalk_stalkMap x p
  exact ((asIso ((X.fromSpecStalk x).stalkMap p)) ≪≫
    Spec.stalkIso (X.presheaf.stalk x) p).commRingCatIsoToRingEquiv

/-- The dimension of the local ring at the point represented by `p` in
`Spec 𝒪_{X,x}` is the height of `p`. -/
theorem Scheme.ringKrullDim_stalk_fromSpecStalk_eq_height
    (X : Scheme.{u}) (x : X) (p : PrimeSpectrum (X.presheaf.stalk x)) :
    ringKrullDim (X.presheaf.stalk (X.fromSpecStalk x p)) =
      p.asIdeal.height := by
  have := X.isIso_fromSpecStalk_stalkMap x p
  exact (dimension_at_image (X.fromSpecStalk x) p).trans
    (ringKrullDim_stalk_spec (X.presheaf.stalk x) p)

/-- The residue field at a point represented in the spectrum of a stalk is
canonically the residue field of the corresponding prime of that stalk. -/
noncomputable def Scheme.residueFieldFromSpecStalkEquiv
    (X : Scheme.{u}) (x : X) (p : PrimeSpectrum (X.presheaf.stalk x)) :
    X.residueField (X.fromSpecStalk x p) ≃+* p.asIdeal.ResidueField := by
  exact IsLocalRing.ResidueField.mapEquiv
    (X.stalkFromSpecStalkEquivLocalization x p)

theorem IsOpenImmersion.ringKrullDim_stalk_eq
    {U X : Scheme.{u}} (i : U ⟶ X) [IsOpenImmersion i] (u : U) :
    ringKrullDim (U.presheaf.stalk u) = ringKrullDim (X.presheaf.stalk (i.base u)) :=
  (dimension_at_image i u).symm

end AlgebraicGeometry
