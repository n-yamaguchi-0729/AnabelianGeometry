/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.AffineCurves.MultiplicativeLine.LaurentKummerAlgebra
public import Nyll.EtaleFundamentalGroups.GaloisCovers.Basic
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Actual connected finite-etale Kummer covers of every positive degree

Taking the spectrum of the explicit Kummer algebra produces the cover. Its source is
connected because the algebra is a domain, and its actual geometric fibre has the
prescribed cardinality by the power basis and the finite-etale rank comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.GeometricFundamentalGroup

universe u

/-- The spectrum morphism of the explicit Laurent Kummer algebra. -/
def laurentKummerProjection (K : Type u) [Field K] (n : ℕ) :
    Spec (.of (LaurentKummerAlgebra K n)) ⟶ Spec (.of (LaurentPolynomial K)) :=
  Spec.map (CommRingCat.ofHom
    (AdjoinRoot.of (X ^ n - C (LaurentPolynomial.T 1 : LaurentPolynomial K))))

/-- The named actual finite-etale Laurent Kummer cover of positive degree. -/
def laurentKummerCover (K : Type u) [Field K] [CharZero K]
    (n : ℕ) (hn : 0 < n) : FiniteEtale (Spec (.of (LaurentPolynomial K))) := by
  have hnK : IsUnit (n : K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')
  have hnA : IsUnit (n : LaurentPolynomial K) := by
    simpa only [map_natCast] using hnK.map (algebraMap K (LaurentPolynomial K))
  let t := (LaurentPolynomial.isUnit_T (R := K) 1).unit
  have : IsFiniteEtale (laurentKummerProjection K n) := by
    change IsFiniteEtale (Spec.map (CommRingCat.ofHom
      (algebraMap (LaurentPolynomial K) (LaurentKummerAlgebra K n))))
    rw [IsFiniteEtale.SpecMap_iff, CommRingCat.hom_ofHom,
      RingHom.finiteEtale_algebraMap_iff]
    exact ⟨Stacks.Kummer.etale_adjoinRoot_unit hnA hn.ne' t,
      Stacks.Kummer.finite_adjoinRoot_unit hn.ne' t⟩
  exact FiniteEtale.mk (laurentKummerProjection K n)

/-- Every positive degree occurs for an actual connected finite-etale cover of the Laurent
chart, uniformly at every separably closed geometric point. -/
theorem exists_connected_finite_etale_laurent_of_degree
    (K : Type u) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) :
    ∃ Y : FiniteEtale (Spec (CommRingCat.of (LaurentPolynomial K))),
      ConnectedSpace Y.left ∧
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω]
        (ξ : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (LaurentPolynomial K))),
        Nat.card ((fiber ξ).obj Y) = n := by
  let A := LaurentPolynomial K
  let S := LaurentKummerAlgebra K n
  have hdomain : IsDomain S := isDomain_laurentKummerAlgebra K hn
  obtain ⟨hfinite, hfree, hrank⟩ := finite_free_finrank_laurentKummerAlgebra K hn
  let Y := laurentKummerCover K n hn
  have connected : ConnectedSpace Y.left := by
    change ConnectedSpace (PrimeSpectrum S)
    infer_instance
  refine ⟨Y, connected, ?_⟩
  intro Ω fieldΩ closedΩ ξ
  rw [natCard_fiber_eq_finrank ξ Y]
  change (laurentKummerProjection K n).finrank (ξ (IsLocalRing.closedPoint Ω)) = n
  exact (Scheme.Hom.finrank_SpecMap_algebraMap A S _).trans
    ((congrFun (Module.rankAtStalk_eq_finrank_of_free (R := A) (M := S)) _).trans hrank)

end AnabelianGeometry.GeometricFundamentalGroup
