/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConnectedFibreDeckQuotient
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteQuotientRealization
public import Nyll.ProCGroups.Abelian.SigmaMixedSurjectivity

/-! # Relative finite covers of an open curve in residue characteristic zero -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups ProCGroups ProCGroups.ProC

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- The degree of a finite étale Galois cover is a unit over a local
ring of residue characteristic zero. -/
theorem isUnit_card_aut_finiteEtale_residueCharZero
    (B : Type u) [CommRing B] [IsLocalRing B] [CharZero (IsLocalRing.ResidueField B)]
    {U : Scheme.{u}} [ConnectedSpace U] (W : FiniteEtale U) [IsGalois W] :
    IsUnit ((Nat.card (Aut W) : ℕ) : B) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [map_natCast, Nat.cast_ne_zero]
  exact Nat.ne_of_gt Nat.card_pos

variable (B : CommRingCat.{u}) [IsDomain B] [CharZero B] [IsRegularRing B]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    [CharZero (IsLocalRing.ResidueField B)]
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec B) [SmoothOfRelativeDimension 1 f] [IsProper f]
    (I : X.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ f)]
    (O : X.Opens) [Nonempty O] (hO : (O : Set X) = (I.support : Set X)ᶜ)

include I hO in
/-- The relative finite étale Galois cover of a marked open in residue
characteristic zero has its original smooth proper compactification. -/
theorem exists_smoothProper_compactification_of_galois_openCover_residueCharZero
    (W : FiniteEtale (O : Scheme)) [IsGalois W] :
    ∃ (Y : Scheme.{u}) (n : Y ⟶ X) (i : W.left ⟶ Y) (_ : IsIntegral Y),
      IsNormalIntegral Y ∧ IsFinite n ∧ IsPullback i W.hom n O.ι ∧ IsOpenImmersion i ∧
        Set.range i = ((I.comap n).radical.support : Set Y)ᶜ ∧
        SmoothOfRelativeDimension 1 (n ≫ f) ∧ IsProper (n ≫ f) ∧
        GeometricallyConnected (n ≫ f) ∧
        IsFiniteEtale ((I.comap n).radical.subschemeι ≫ n ≫ f) := by
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  exact Kummer.exists_smoothProper_compactification_of_galois_openCover B X f I O hO W
    (isUnit_card_aut_finiteEtale_residueCharZero B W)

include I hO in
/-- A geometric fibre of a marked open over the strictly henselian
residue-characteristic-zero base detects every finite deck quotient. -/
theorem fundamentalGroupHom_marked_geometricFibre_surjective_residueCharZero
    {K Ω : Type u} [Field K] [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of K) ⟶ Spec B) [ConnectedSpace (Limits.pullback s (O.ι ≫ f) : Scheme)]
    (x : Spec (.of Ω) ⟶ Limits.pullback s (O.ι ≫ f)) :
    Function.Surjective (fundamentalGroupHom (Limits.pullback.snd s (O.ι ≫ f)) x) := by
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  let g := Limits.pullback.snd s (O.ι ≫ f)
  let y := x ≫ g
  let P := ProfiniteGrp.of π₁ᵉᵗ(y)
  apply Abelian.MixedAbelianProSigma.surjective_of_surjective_openNormalQuotients P
  intro U
  obtain ⟨W, hW, w, e, he⟩ :=
    exists_galoisCover_quotient_mulEquiv y _ U.quotientProj U.quotientProj_surjective
  let : IsGalois W := hW
  have hDeck := relativeGaloisCoverQuotient_geometricFibre_surjective B X f I O hO W
    (isUnit_card_aut_finiteEtale_residueCharZero B W) s x w
  intro a
  obtain ⟨v, hv⟩ := hDeck (e.symm a)
  refine ⟨v, ?_⟩
  exact (DFunLike.congr_fun he (fundamentalGroupHom g x v)).symm.trans
    ((congrArg e hv).trans (e.apply_symm_apply a))

end AlgebraicGeometry.FiniteEtale
