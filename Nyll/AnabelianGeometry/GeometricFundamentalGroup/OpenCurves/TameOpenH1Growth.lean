/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.FixedPrimeH1Growth
public import Nyll.AlgebraicCurves.Models.Ramification.TameOpenCoverEuler
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverSeparability
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveH1Cardinality
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverInvariants

/-!
# Fixed-prime deck detection on an actual tame open-cover square

The original finite etale cover supplies separability and the actual degree. Tame
Riemann--Hurwitz supplies strict growth of the actual H1 exponent, contradicting invariant
prime-power cohomology via transfer. This is the geometric step; the finite-tame-category
ramification comparison supplies its classical tame-index condition separately.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open EtaleFundamentalGroups.Cohomology
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- A nontrivial tame Galois open cover of a hyperbolic curve has nontrivial deck action
on some power of any fixed invertible prime. Actual degree and H1 ranks are proved. -/
theorem not_all_fixedPrime_finiteH1_trivial_of_tame_open_square
    {K F E : Type} [Field K] [IsAlgClosed K]
    [Field F] [Field E] [Algebra K F] [Algebra K E]
    (M : CurveModel K F) (N : CurveModel K E)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (hboundary : (M.openBoundaryPlaces j).Nonempty)
    (hhyperbolic : 0 <
      2 * (genusFF K F : ℤ) + (M.openBoundaryPlaces_finite j).toFinset.card - 2)
    (W : FiniteEtale X) [IsGalois W] (σ : Aut W) (hσ : σ ≠ 1)
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hsurj : Function.Surjective d)
    (k : W.left ⟶ N.C) [IsOpenImmersion k]
    (hsquare : k ≫ d = W.hom ≫ j)
    (hb : ∀ y : N.C, y ∉ Set.range k ↔ d y ∉ Set.range j)
    (htame : ∀ w : Place K E,
      IsUnit ((Place.ramificationIndexAlong (M.finiteCurveFieldMap N d hd hsurj) w : ℕ) : K))
    (p : ℕ) (hp : p.Prime) (hpunit : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ W.left) :
    ¬ (∀ (m : ℕ) (τ : Aut W) c,
      constantCohomologyPullback τ.asIso.hom.left
        (AddCommGrpCat.of (Additive (rootsOfUnity (p ^ m) K))) 1 c = c) := by
  classical
  have : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  have : IsIntegral ((Functor.id Scheme).obj W.left) := inferInstanceAs (IsIntegral W.left)
  have : IsIntegral ((Functor.fromPUnit X).obj W.right) := inferInstanceAs (IsIntegral X)
  have : IsFiniteEtale W.hom := W.prop
  have : CompactSpace W.left :=
    QuasiCompact.compactSpace_of_compactSpace (X := W.left) (Y := X) W.hom
  have : Etale (k ≫ d) := by rw [hsquare]; infer_instance
  have hsep := separableAlong_openCover_of_actual_square M N j W d hd hsurj k hsquare
  have hNboundary := openBoundary_nonempty_of_finiteEtale_square
    M N j W d hd hsurj k hsquare hb hboundary
  let : Fintype (M.openBoundaryPlaces j) := (M.openBoundaryPlaces_finite j).fintype
  let : Fintype (N.openBoundaryPlaces k) := (N.openBoundaryPlaces_finite k).fintype
  obtain ⟨v, hv⟩ := hboundary
  obtain ⟨w, hw⟩ := hNboundary
  have hSpos : 0 < Fintype.card (M.openBoundaryPlaces j) :=
    Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
  have hTpos : 0 < Fintype.card (N.openBoundaryPlaces k) :=
    Fintype.card_pos_iff.mpr ⟨⟨w, hw⟩⟩
  have hRH := M.two_mul_genus_add_openBoundary_sub_two_eq_of_tame
    N d hd hsurj hsep htame j k hb
  rw [Set.Finite.card_toFinset, Set.Finite.card_toFinset] at hRH
  have hH := hhyperbolic
  rw [Set.Finite.card_toFinset] at hH
  have hdegree : 1 < finrankAlong K (M.finiteCurveFieldMap N d hd hsurj) := by
    rw [finrankAlong_openCover_eq_actual M N j W d hd hsurj k hsquare]
    exact one_lt_functionField_degree_of_nontrivial_galois_deck W σ hσ
  have hdZ : (1 : ℤ) < finrankAlong K (M.finiteCurveFieldMap N d hd hsurj) := by
    exact_mod_cast hdegree
  have hstrict :
      2 * (genusFF K F : ℤ) + Fintype.card (M.openBoundaryPlaces j) - 2 <
        2 * (genusFF K E : ℤ) + Fintype.card (N.openBoundaryPlaces k) - 2 := by
    nlinarith [hRH, hH, hdZ]
  have hdim : 2 * genusFF K F + (Nat.card (M.openBoundaryPlaces j) - 1) <
      2 * genusFF K E + (Nat.card (N.openBoundaryPlaces k) - 1) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    omega
  intro hinv
  have hle := finiteH1_exponent_le_of_fixedPrime_deckInvariant (S := X)
    W geom p hp hpunit
    (2 * genusFF K F + (Nat.card (M.openBoundaryPlaces j) - 1))
    (2 * genusFF K E + (Nat.card (N.openBoundaryPlaces k) - 1))
    (fun n hn => natCard_finiteH1_eq_pow_genus_boundary_of_isUnit M j n hn (geom ≫ W.hom))
    (fun n hn => natCard_finiteH1_eq_pow_genus_boundary_of_isUnit N k n hn geom) hinv
  exact (not_lt_of_ge hle) hdim

end AnabelianGeometry
