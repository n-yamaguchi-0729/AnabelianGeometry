/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.TameGaloisCoverGeometry
public import Nyll.EtaleFundamentalGroups.GaloisCovers.NormalDeckIntermediate
public import Nyll.EtaleFundamentalGroups.GaloisCovers.TameIntermediateDegree

/-!
# Fixed-prime faithfulness for actual tame open covers

Original connected tame covers have actual Euler characteristics which multiply by their
original degrees. Strict degree growth in a relative Galois tower contradicts the uniform
transfer bound on H1. The normal joint cohomology kernel then gives elementwise faithfulness
on an original Galois cover, in every characteristic at any invertible prime.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open EtaleFundamentalGroups.Cohomology AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- Transfer cannot make every fixed-prime H1 action trivial in a nontrivial
relative Galois tower of original connected tame hyperbolic covers. -/
theorem not_all_fixedPrime_finiteH1_trivial_tame_normalIntermediate
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hboundary : (M.openBoundaryPlaces j).Nonempty)
    (hhyperbolic : 0 <
      2 * (genusFF K F : ℤ) + (M.openBoundaryPlaces_finite j).toFinset.card - 2)
    (A B : FiniteEtale X) [IsConnected A] [IsConnected B] [ConnectedSpace B.left]
    (htame : Tame.IsTame M.toBase j A)
    (f : A ⟶ B) [IsGalois (C := FiniteEtale B.left) (FiniteEtale.mk f.left)]
    (σ : Aut (FiniteEtale.mk f.left)) (hσ : σ ≠ 1)
    (p : ℕ) (hp : p.Prime) (hpunit : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ A.left) :
    ¬ (∀ (m : ℕ) (τ : Aut (FiniteEtale.mk f.left)) c,
      constantCohomologyPullback τ.asIso.hom.left
        (AddCommGrpCat.of (Additive (rootsOfUnity (p ^ m) K))) 1 c = c) := by
  classical
  have : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
  have : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
  have : IsNormalIntegral B.left := isNormalIntegral_left_of_isConnected_finiteEtale B
  have : IsLocallyNoetherian B.left := isLocallyNoetherian_left_finiteEtale B
  have : IsIntegral ((Functor.id Scheme).obj A.left) := inferInstanceAs (IsIntegral A.left)
  have : IsIntegral ((Functor.id Scheme).obj B.left) := inferInstanceAs (IsIntegral B.left)
  have : IsIntegral ((Functor.fromPUnit X).obj A.right) := inferInstanceAs (IsIntegral X)
  have : IsIntegral ((Functor.fromPUnit X).obj B.right) := inferInstanceAs (IsIntegral X)
  have : IsFiniteEtale A.hom := A.prop
  have : IsFiniteEtale B.hom := B.prop
  have : Surjective A.hom := IsFiniteEtale.surjective A.hom
  have : Surjective B.hom := IsFiniteEtale.surjective B.hom
  have : CompactSpace A.left :=
    QuasiCompact.compactSpace_of_compactSpace (X := A.left) (Y := X) A.hom
  have : CompactSpace B.left :=
    QuasiCompact.compactSpace_of_compactSpace (X := B.left) (Y := X) B.hom
  let cA := A.hom ≫ j ≫ M.toBase
  let cB := B.hom ≫ j ≫ M.toBase
  let : Algebra K A.left.functionField := (baseToFunctionField cA).toAlgebra
  let : Algebra K B.left.functionField := (baseToFunctionField cB).toAlgebra
  obtain ⟨N, dA, kA, hdA, hfinA, hkA, hsA, hbA⟩ :=
    exists_open_cover_curveModel_square_boundary_of_perfectField M j A
  obtain ⟨P, dB, kB, hdB, hfinB, hkB, hsB, hbB⟩ :=
    exists_open_cover_curveModel_square_boundary_of_perfectField M j B
  have : IsOpenImmersion kA := hkA
  have : IsOpenImmersion kB := hkB
  have : IsFinite dA := hfinA
  have : IsFinite dB := hfinB
  have hsurjA :=
    surjective_finite_extension_of_open_square j A.hom A.hom.surjective kA dA hsA
  have hsurjB :=
    surjective_finite_extension_of_open_square j B.hom B.hom.surjective kB dB hsB
  have : Etale (kA ≫ dA) := by rw [hsA]; infer_instance
  have : Etale (kB ≫ dB) := by rw [hsB]; infer_instance
  have hsepA := separableAlong_openCover_of_actual_square M N j A dA hdA hsurjA kA hsA
  have hsepB := separableAlong_openCover_of_actual_square M P j B dB hdB hsurjB kB hsB
  have htameB := Tame.isTame_of_hom_from_isTame M.toBase j A B f htame
  have hRHA := M.two_mul_genus_add_openBoundary_sub_two_eq_of_tame N dA hdA hsurjA
    hsepA (isUnit_ramificationIndexAlong_of_isTame M N j A htame dA hdA hsurjA kA hsA hbA)
    j kA hbA
  have hRHB := M.two_mul_genus_add_openBoundary_sub_two_eq_of_tame P dB hdB hsurjB
    hsepB (isUnit_ramificationIndexAlong_of_isTame M P j B htameB dB hdB hsurjB kB hsB hbB)
    j kB hbB
  have hAboundary :=
    openBoundary_nonempty_of_finiteEtale_square M N j A dA hdA hsurjA kA hsA hbA hboundary
  have hBboundary :=
    openBoundary_nonempty_of_finiteEtale_square M P j B dB hdB hsurjB kB hsB hbB hboundary
  let : Fintype (N.openBoundaryPlaces kA) := (N.openBoundaryPlaces_finite kA).fintype
  let : Fintype (P.openBoundaryPlaces kB) := (P.openBoundaryPlaces_finite kB).fintype
  let : Fintype (M.openBoundaryPlaces j) := (M.openBoundaryPlaces_finite j).fintype
  have hApos : 0 < Fintype.card (N.openBoundaryPlaces kA) :=
    Fintype.card_pos_iff.mpr hAboundary.to_subtype
  have hBpos : 0 < Fintype.card (P.openBoundaryPlaces kB) :=
    Fintype.card_pos_iff.mpr hBboundary.to_subtype
  let : Algebra X.functionField A.left.functionField := finiteEtaleFunctionFieldAlgebra A
  let : Algebra X.functionField B.left.functionField := finiteEtaleFunctionFieldAlgebra B
  have hdegree := functionField_degree_lt_of_nontrivial_intermediate_deck A B f σ hσ
  change Module.finrank X.functionField B.left.functionField <
    Module.finrank X.functionField A.left.functionField at hdegree
  rw [finrankAlong_openCover_eq_actual M N j A dA hdA hsurjA kA hsA,
    Set.Finite.card_toFinset, Set.Finite.card_toFinset] at hRHA
  rw [finrankAlong_openCover_eq_actual M P j B dB hdB hsurjB kB hsB,
    Set.Finite.card_toFinset, Set.Finite.card_toFinset] at hRHB
  have hhyper := hhyperbolic
  rw [Set.Finite.card_toFinset] at hhyper
  have hdegreeZ : (Module.finrank X.functionField B.left.functionField : ℤ) <
      Module.finrank X.functionField A.left.functionField := by exact_mod_cast hdegree
  have hstrict :
      2 * (genusFF K B.left.functionField : ℤ) + Fintype.card (P.openBoundaryPlaces kB) - 2 <
        2 * (genusFF K A.left.functionField : ℤ) + Fintype.card (N.openBoundaryPlaces kA) - 2 := by
    nlinarith [hRHA, hRHB, hhyper, hdegreeZ]
  have hdim :
      2 * genusFF K B.left.functionField + (Nat.card (P.openBoundaryPlaces kB) - 1) <
        2 * genusFF K A.left.functionField + (Nat.card (N.openBoundaryPlaces kA) - 1) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    omega
  intro hinv
  have : ConnectedSpace (FiniteEtale.mk f.left).left :=
    inferInstanceAs (ConnectedSpace A.left)
  have hle := finiteH1_exponent_le_of_fixedPrime_deckInvariant
    (FiniteEtale.mk f.left) geom p hp hpunit
    (2 * genusFF K B.left.functionField + (Nat.card (P.openBoundaryPlaces kB) - 1))
    (2 * genusFF K A.left.functionField + (Nat.card (N.openBoundaryPlaces kA) - 1))
    (fun n hn => natCard_finiteH1_eq_pow_genus_boundary_of_isUnit P kB n hn (geom ≫ f.left))
    (fun n hn => natCard_finiteH1_eq_pow_genus_boundary_of_isUnit N kA n hn geom) hinv
  exact (not_lt_of_ge hle) hdim

/-- The actual deck action on all powers of one invertible prime is faithful
for every tame Galois cover of an open hyperbolic curve, in any characteristic. -/
theorem tame_open_deck_eq_one_of_fixedPrime_finiteH1_trivial
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hboundary : (M.openBoundaryPlaces j).Nonempty)
    (hhyperbolic : 0 <
      2 * (genusFF K F : ℤ) + (M.openBoundaryPlaces_finite j).toFinset.card - 2)
    (A : FiniteEtale X) [IsGalois A] (htame : Tame.IsTame M.toBase j A)
    (p : ℕ) (hp : p.Prime) (hpunit : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ A.left) (σ : Aut A)
    (hσ : ∀ m c, constantCohomologyPullback σ.asIso.hom.left
      (AddCommGrpCat.of (Additive (rootsOfUnity (p ^ m) K))) 1 c = c) : σ = 1 := by
  classical
  have : ConnectedSpace A.left := FiniteEtale.connectedSpace_left_of_isConnected A
  let C (m : ℕ) := AddCommGrpCat.of (Additive (rootsOfUnity (p ^ m) K))
  have hfin (m : ℕ) : Finite (C m) := by
    let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
    infer_instance
  let : ∀ m, Finite (C m) := hfin
  by_contra hne
  obtain ⟨B, hB, hBc, f, hG, ⟨ρ, hρ⟩, hinv⟩ :=
    exists_normalIntermediate_of_finiteH1FamilyTrivial A geom σ hne C hσ
  exact not_all_fixedPrime_finiteH1_trivial_tame_normalIntermediate
    M j hboundary hhyperbolic A B htame f ρ hρ p hp hpunit geom hinv

end AnabelianGeometry
