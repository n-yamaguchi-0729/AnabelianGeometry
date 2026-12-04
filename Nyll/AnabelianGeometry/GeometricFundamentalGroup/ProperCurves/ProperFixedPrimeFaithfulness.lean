/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.FixedPrimeH1Growth
public import Nyll.EtaleFundamentalGroups.Cohomology.FixedPrimeIntermediate
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperIntermediateH1

/-!
# Fixed-prime faithfulness of proper hyperbolic deck groups

The cyclic intermediate cover is chosen once for every prime-power level. Its actual smooth
proper models supply all finite H1 counts and the strict genus increase. Transfer with its
bounded kernel then contradicts trivial deck action. The prime need only be invertible in
the base field, and may divide the covering degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve NeronModelInfra
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open EtaleFundamentalGroups.Cohomology

namespace AnabelianGeometry

/-- A nontrivial actual Galois intermediate cover of a proper hyperbolic curve has
nontrivial deck action at some power of any specified invertible prime. -/
theorem not_all_fixedPrime_finiteH1_trivial_intermediate
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) (hg : 2 ≤ genusFF K F)
    (A B : FiniteEtale M.C) [IsConnected A] [ConnectedSpace B.left]
    (f : A ⟶ B)
    [CategoryTheory.PreGaloisCategory.IsGalois (C := FiniteEtale B.left) (FiniteEtale.mk f.left)]
    (σ : Aut (FiniteEtale.mk f.left)) (hσ : σ ≠ 1)
    (p : ℕ) (hp : p.Prime) (hpunit : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ A.left) :
    ¬ (∀ (m : ℕ) (τ : Aut (FiniteEtale.mk f.left)) c,
      constantCohomologyPullback τ.asIso.hom.left
        (AddCommGrpCat.of (Additive (rootsOfUnity (p ^ m) K))) 1 c = c) := by
  have : IsConnected B := FiniteEtale.isConnected_of_connectedSpace_left B
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase x).2)
  have : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
  have : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
  let cA : A.left ⟶ Spec (.of K) := A.hom ≫ M.toBase
  let cB : B.left ⟶ Spec (.of K) := B.hom ≫ M.toBase
  let : Algebra K A.left.functionField := (baseToFunctionField cA).toAlgebra
  let : Algebra K B.left.functionField := (baseToFunctionField cB).toAlgebra
  obtain ⟨hA, hFA, N, eN, heN, _⟩ :=
    exists_curveModel_of_connected_finiteEtale M A
  obtain ⟨hB, hFB, P, eP, heP, hgP⟩ :=
    exists_curveModel_of_connected_finiteEtale M B
  have : Smooth P.toBase := SmoothOfRelativeDimension.smooth 1 P.toBase
  have : IsNormalIntegral P.C := IsNormalIntegral.of_stalks P.C
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk P.toBase x).2)
  have : GeometricallyIntegral P.toBase := geometricallyIntegral_of_isAlgClosed P.toBase
  have : GeometricallyIntegral N.toBase := geometricallyIntegral_of_isAlgClosed N.toBase
  obtain ⟨εP⟩ := P.nonempty_rationalPoint
  obtain ⟨εN⟩ := N.nonempty_rationalPoint
  let d : N.C ⟶ P.C := eN.hom ≫ f.left ≫ eP.inv
  have : IsFiniteEtale eN.hom := ⟨⟩
  have : IsFiniteEtale eP.inv := ⟨⟩
  have : IsFiniteEtale d := by dsimp only [d]; infer_instance
  have hbase : f.left ≫ cB = cA := by
    dsimp only [cA, cB]
    have hw : f.left ≫ B.hom = A.hom := f.w
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun q => q ≫ M.toBase) hw)
  have hd : d ≫ P.toBase = N.toBase := by
    calc
      d ≫ P.toBase = eN.hom ≫ f.left ≫ cB := by
        dsimp only [d]
        rw [← heP]
        simp only [Category.assoc, eP.inv_hom_id_assoc, cB]
      _ = eN.hom ≫ cA := congrArg (fun q => eN.hom ≫ q) hbase
      _ = N.toBase := heN
  have hsq : d ≫ eP.hom = eN.hom ≫ f.left := by
    dsimp only [d]
    simp only [Category.assoc, eP.inv_hom_id, Category.comp_id]
  obtain ⟨ρ, hρ⟩ := FiniteEtale.exists_nontrivial_deck_of_iso_square
    eN eP d f.left hsq σ hσ
  have hdeg := P.one_lt_finrankAlong_of_nontrivial_deck N d hd ρ hρ
  have hRH := P.two_mul_genus_sub_two_eq_finiteEtale N d hd
  have hgZ : (2 : ℤ) ≤ genusFF K B.left.functionField := by
    exact_mod_cast hgP hg
  have hdZ : (1 : ℤ) < finrankAlong K (P.finiteEtaleFieldMap N d hd) := by
    exact_mod_cast hdeg
  have hgenusZ : (genusFF K B.left.functionField : ℤ) < genusFF K A.left.functionField := by
    nlinarith
  have hgenus : genusFF K B.left.functionField < genusFF K A.left.functionField := by
    exact_mod_cast hgenusZ
  have hPcard (n : ℕ+) (hn : IsUnit ((n : ℕ) : K)) :
      Nat.card (Sheaf.H.{0}
        ((constantSheaf B.left.smallEtaleTopology AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K)))) 1) =
        (n : ℕ) ^ (2 * genusFF K B.left.functionField) := by
    exact (Nat.card_congr (constantFiniteH1PullbackEquiv eP
      (geom ≫ f.left ≫ eP.inv)
      (AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K)))).toEquiv).trans
        (P.natCard_finiteH1_eq_pow_genus_of_isUnit εP n hn (geom ≫ f.left ≫ eP.inv))
  have hNcard (n : ℕ+) (hn : IsUnit ((n : ℕ) : K)) :
      Nat.card (Sheaf.H.{0}
        ((constantSheaf A.left.smallEtaleTopology AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K)))) 1) =
        (n : ℕ) ^ (2 * genusFF K A.left.functionField) := by
    exact (Nat.card_congr (constantFiniteH1PullbackEquiv eN (geom ≫ eN.inv)
      (AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K)))).toEquiv).trans
        (N.natCard_finiteH1_eq_pow_genus_of_isUnit εN n hn (geom ≫ eN.inv))
  intro hinv
  have : ConnectedSpace (FiniteEtale.mk f.left).left :=
    inferInstanceAs (ConnectedSpace A.left)
  have hle := finiteH1_exponent_le_of_fixedPrime_deckInvariant (S := B.left)
    (FiniteEtale.mk f.left) geom p hp hpunit
    (2 * genusFF K B.left.functionField) (2 * genusFF K A.left.functionField)
    hPcard hNcard hinv
  omega

/-- Every nonidentity deck transformation of a proper hyperbolic curve is detected
by finite H1 at a power of the specified invertible prime, in arbitrary characteristic. -/
theorem deck_eq_one_of_fixedPrime_finiteH1_trivial
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) (hg : 2 ≤ genusFF K F)
    (A : FiniteEtale M.C) [IsGalois A]
    (p : ℕ) (hp : p.Prime) (hpunit : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ A.left) (σ : Aut A)
    (hσ : ∀ (m : ℕ) c,
      constantCohomologyPullback σ.asIso.hom.left
        (AddCommGrpCat.of (Additive (rootsOfUnity (p ^ m) K))) 1 c = c) :
    σ = 1 := by
  classical
  have : ConnectedSpace A.left := FiniteEtale.connectedSpace_left_of_isConnected A
  let C (m : ℕ) := AddCommGrpCat.of (Additive (rootsOfUnity (p ^ m) K))
  have : ∀ m : ℕ, Finite (C m) := fun m => by
    let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
    exact inferInstanceAs (Finite (Additive (rootsOfUnity (p ^ m) K)))
  by_contra hne
  obtain ⟨B, hB, f, hG, ⟨ρ, hρ⟩, hinv⟩ :=
    exists_cyclicIntermediate_of_finiteH1FamilyTrivial A geom σ hne C hσ
  have : IsConnected B := FiniteEtale.isConnected_of_connectedSpace_left B
  have : CategoryTheory.PreGaloisCategory.IsGalois
    (C := FiniteEtale B.left) (FiniteEtale.mk f.left) := hG
  exact not_all_fixedPrime_finiteH1_trivial_intermediate
    M hg A B f ρ hρ p hp hpunit geom hinv

end AnabelianGeometry
