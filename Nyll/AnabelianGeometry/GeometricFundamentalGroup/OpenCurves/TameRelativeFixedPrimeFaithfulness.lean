/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.TameFixedPrimeFaithfulness

/-!
# Fixed-prime faithfulness above every original connected tame cover

Both levels remain original finite etale covers of the hyperbolic curve. The relative Galois
deck action is faithful even when neither level is Galois over the original curve. A cyclic
intermediate is composed with the actual lower cover and tested by the two original Euler
formulas.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open EtaleFundamentalGroups.Cohomology

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- Every relative Galois deck action in an original connected tame covering
tower is detected by powers of one invertible prime, in every characteristic. -/
theorem tame_relative_deck_eq_one_of_fixedPrime_finiteH1_trivial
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
    (p : ℕ) (hp : p.Prime) (hpunit : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ A.left) (σ : Aut (FiniteEtale.mk f.left))
    (hσ : ∀ m c, constantCohomologyPullback σ.asIso.hom.left
      (AddCommGrpCat.of (Additive (rootsOfUnity (p ^ m) K))) 1 c = c) : σ = 1 := by
  classical
  have : ConnectedSpace A.left := FiniteEtale.connectedSpace_left_of_isConnected A
  have : IsFiniteEtale B.hom := B.prop
  let R := FiniteEtale.mk f.left
  have : ConnectedSpace R.left := inferInstanceAs (ConnectedSpace A.left)
  let C (m : ℕ) := AddCommGrpCat.of (Additive (rootsOfUnity (p ^ m) K))
  have hfin (m : ℕ) : Finite (C m) := by
    let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
    infer_instance
  let : ∀ m, Finite (C m) := hfin
  by_contra hne
  obtain ⟨D, hD, q, hqGal, ⟨ρ, hρ⟩, hinv⟩ :=
    exists_cyclicIntermediate_of_finiteH1FamilyTrivial R geom σ hne C hσ
  have : ConnectedSpace D.left := hD
  have : IsFiniteEtale D.hom := D.prop
  let Dtotal : FiniteEtale X := FiniteEtale.mk (D.hom ≫ B.hom)
  have : ConnectedSpace Dtotal.left := hD
  have : IsConnected Dtotal := FiniteEtale.isConnected_of_connectedSpace_left Dtotal
  let qtotal : A ⟶ Dtotal := MorphismProperty.Over.homMk q.left (by
    change q.left ≫ (D.hom ≫ B.hom) = A.hom
    rw [← Category.assoc, MorphismProperty.Over.w q]
    exact MorphismProperty.Over.w f)
  have : IsGalois (C := FiniteEtale Dtotal.left) (FiniteEtale.mk qtotal.left) := hqGal
  exact not_all_fixedPrime_finiteH1_trivial_tame_normalIntermediate
    M j hboundary hhyperbolic A Dtotal htame qtotal ρ hρ p hp hpunit geom hinv

end AnabelianGeometry
