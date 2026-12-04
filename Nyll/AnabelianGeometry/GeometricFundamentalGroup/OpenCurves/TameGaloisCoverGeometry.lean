/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.TameOpenPlaceIndices
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PerfectOpenCoverSquare
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.TameOpenH1Growth
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverSquareBoundary

/-!
# Geometry and fixed-prime cohomology of actual tame Galois covers

The original tame-cover condition supplies the classical local indices. The actual
compactification therefore satisfies tame Riemann--Hurwitz and remains hyperbolic in
arbitrary characteristic. A nontrivial actual tame Galois deck group acts nontrivially on
some fixed-prime coefficient.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open EtaleFundamentalGroups.Cohomology

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The original connected tame cover has a hyperbolic compactification with the
actual boundary. The local tame indices and Euler formula are proved internally. -/
theorem exists_hyperbolic_tame_cover_model
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (W : FiniteEtale X) [IsConnected W] (htame : Tame.IsTame M.toBase j W)
    (hhyperbolic : 0 <
      2 * (genusFF K F : ℤ) + (M.openBoundaryPlaces_finite j).toFinset.card - 2) :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let cW : W.left ⟶ Spec (.of K) := W.hom ≫ j ≫ M.toBase
    let : Algebra K W.left.functionField := (baseToFunctionField cW).toAlgebra
    ∃ (N : CurveModel K W.left.functionField)
      (d : N.C ⟶ M.C) (k : W.left ⟶ N.C) (_ : IsOpenImmersion k),
      d ≫ M.toBase = N.toBase ∧ IsFinite d ∧ k ≫ d = W.hom ≫ j ∧
      (∀ y : N.C, y ∉ Set.range k ↔ d y ∉ Set.range j) ∧
      0 < 2 * (genusFF K W.left.functionField : ℤ) +
        (N.openBoundaryPlaces_finite k).toFinset.card - 2 := by
  intro hIntegral cW algW
  have : IsIntegral ((Functor.id Scheme).obj W.left) := hIntegral
  have : IsIntegral ((Functor.fromPUnit X).obj W.right) := inferInstanceAs (IsIntegral X)
  obtain ⟨N, d, k, hd, hfinite, hk, hsquare, hb⟩ :=
    exists_open_cover_curveModel_square_boundary_of_perfectField M j W
  have : IsOpenImmersion k := hk
  have : IsFinite d := hfinite
  have : IsFiniteEtale W.hom := W.prop
  have : Surjective W.hom := IsFiniteEtale.surjective W.hom
  have hsurj : Function.Surjective d :=
    surjective_finite_extension_of_open_square j W.hom W.hom.surjective k d hsquare
  have : Etale (k ≫ d) := by rw [hsquare]; infer_instance
  have hsep := separableAlong_openCover_of_actual_square M N j W d hd hsurj k hsquare
  have hind := isUnit_ramificationIndexAlong_of_isTame M N j W htame d hd hsurj k hsquare hb
  have hrh := M.two_mul_genus_add_openBoundary_sub_two_eq_of_tame
    N d hd hsurj hsep hind j k hb
  let φ := M.finiteCurveFieldMap N d hd hsurj
  let : Algebra F W.left.functionField := algebraAlong φ
  have : FiniteDimensional F W.left.functionField :=
    M.finiteCurveFieldMap_finite N d hd hsurj
  have hdegree : (0 : ℤ) < finrankAlong K φ := by
    exact_mod_cast (Module.finrank_pos (R := F) (M := W.left.functionField))
  refine ⟨N, d, k, hk, hd, hfinite, hsquare, hb, ?_⟩
  rw [hrh]
  exact mul_pos hdegree hhyperbolic

end EtaleFundamentalGroups

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- On a nontrivial actual tame Galois cover of an open hyperbolic curve,
some deck element acts nontrivially at a power of any invertible prime. -/
theorem not_all_fixedPrime_finiteH1_trivial_of_isTame
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hboundary : (M.openBoundaryPlaces j).Nonempty)
    (hhyperbolic : 0 <
      2 * (genusFF K F : ℤ) + (M.openBoundaryPlaces_finite j).toFinset.card - 2)
    (W : FiniteEtale X) [IsGalois W] (htame : Tame.IsTame M.toBase j W)
    (σ : Aut W) (hσ : σ ≠ 1)
    (p : ℕ) (hp : p.Prime) (hpunit : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ W.left) :
    ¬ (∀ (m : ℕ) (τ : Aut W) c,
      constantCohomologyPullback τ.asIso.hom.left
        (AddCommGrpCat.of (Additive (rootsOfUnity (p ^ m) K))) 1 c = c) := by
  have hIntegral : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  have : IsIntegral ((Functor.id Scheme).obj W.left) := hIntegral
  have : IsIntegral ((Functor.fromPUnit X).obj W.right) := inferInstanceAs (IsIntegral X)
  let cW := W.hom ≫ j ≫ M.toBase
  let : Algebra K W.left.functionField := (baseToFunctionField cW).toAlgebra
  obtain ⟨N, d, k, hd, hfinite, hk, hsquare, hb⟩ :=
    exists_open_cover_curveModel_square_boundary_of_perfectField M j W
  have : IsOpenImmersion k := hk
  have : IsFinite d := hfinite
  have : IsFiniteEtale W.hom := W.prop
  have : Surjective W.hom := IsFiniteEtale.surjective W.hom
  have hsurj : Function.Surjective d :=
    surjective_finite_extension_of_open_square j W.hom W.hom.surjective k d hsquare
  exact not_all_fixedPrime_finiteH1_trivial_of_tame_open_square M N j hboundary hhyperbolic
    W σ hσ d hd hsurj k hsquare hb
    (isUnit_ramificationIndexAlong_of_isTame M N j W htame d hd hsurj k hsquare hb)
    p hp hpunit geom

end AnabelianGeometry
