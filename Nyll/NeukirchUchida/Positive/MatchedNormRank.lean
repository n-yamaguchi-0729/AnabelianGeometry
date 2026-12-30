/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.CofiniteMatches
public import Nyll.NeukirchUchida.Positive.PrimeNormBasis
import Nyll.NeukirchUchida.Horizontal.Prolongation
import Mathlib.Algebra.Algebra.ZMod

/-! # The common finite-rank bound from matched divisors -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IntermediateField KummerMap Divisors
open Horizontal (prolong)

universe u v w z

variable {K : Type u} {L : Type v} {A : Type w} {B : Type z}
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ih : RealizationAt.{u, v, w, z} p d)
    (hK : Algebra.trdeg (ZMod p) K = ↑(d + 1)) (hL : Algebra.trdeg (ZMod p) L = ↑(d + 1))
    {M F : Type*} [Field M] [Field F] [Algebra M F]
    [Algebra M A] [Algebra F A] [IsScalarTower M F A] [Algebra.IsAlgebraic M A]

include ih hK hL in
private theorem cofinite_matched_units_comp {ι k : Type*} [Field k] [Algebra (ZMod p) k]
    [NormalizationMonoid (MvPolynomial ι k)]
    (R : Type*) [Field R] [Algebra (MvPolynomial ι k) R]
    [IsFractionRing (MvPolynomial ι k) R] [Algebra R M] [FiniteDimensional R M]
    (e : Fin (d + 1) ≃ ι) (b : Bˣ) :
    ∀ᶠ q : PrimeIndex (MvPolynomial ι k) in cofinite, ∀ V : ValuationSubring F,
      (V.comap (algebraMap M F)).comap (algebraMap R M) = (place R q).valuationSubring →
      ∃ U : ValuationSubring A, U.comap (algebraMap F A) = V ∧
        ∃ N : DivisorMatch φ U p d, b ∈ N.W.unitGroup := by
  let _ : Algebra R A := Algebra.compHom A (algebraMap R M)
  have : IsScalarTower R M A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := Algebra.IsAlgebraic.trans R M A
  filter_upwards [cofinite_matched_units (k := k) φ ih hK hL R e b] with q hq
  intro V hV
  obtain ⟨U, hU⟩ := prolong (A := A) V
  have hm : V.comap (algebraMap M F) = U.comap (algebraMap M A) := by
    rw [← hU, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  rw [hm, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq] at hV
  exact ⟨U, hU, hq U hV⟩

variable [Algebra (ZMod p) M] [ExpChar M p] [Algebra.EssFiniteType (ZMod p) M]
    [IsPurelyInseparable M F]

include ih hK hL in
/-- Uniform support at matched divisors supplies a single finite-rank group
of representatives for the norm to any rational subfield of a finite model.
The hypothesis on units is local at a single matched pair. -/
theorem finiteRank_of_matched_units (hM : Algebra.trdeg (ZMod p) M = ↑(d + 1))
    {k : Type*} [Field k] [Finite k] [Algebra k M]
    {s : Set M} (hs : IsTranscendenceBasis k (Subtype.val : s → M))
    (a : ∀ n : ℕ, p.Coprime n → Classes n F)
    (ha : ∀ m n hm hn (d : m ∣ n), reduce d (a n hn) = a m hm)
    (b : Bˣ) (hu : ∀ {U : ValuationSubring A} (N : DivisorMatch φ U p d),
      b ∈ N.W.unitGroup → ∀ n hn, a n hn ∈ unitClasses (U.comap (algebraMap F A)) n) :
    ∃ T : Submodule ℤ (Additive (adjoin k s)ˣ), T.FG ∧
      ∀ n hn, ∃ y : T, descendedNorm (adjoin k s) M p hn (a n hn) =
        classOf n y.val.toMul := by
  let R := adjoin k s
  have : CharP M p := charP_of_injective_ringHom (algebraMap (ZMod p) M).injective p
  have : CharP k p := (algebraMap k M).charP (algebraMap k M).injective p
  let _ : Algebra (ZMod p) k := ZMod.algebra _ _
  have : IsScalarTower (ZMod p) k M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : Algebra.EssFiniteType k M := Algebra.EssFiniteType.of_comp (ZMod p) k M
  have ht := lift_trdeg_add_eq (ZMod p) k M
  rw [trdeg_eq_zero (R := ZMod p) (A := k), Cardinal.lift_zero, zero_add, hM,
    Cardinal.lift_natCast] at ht
  have he : Algebra.trdeg k M = ↑(d + 1) := Cardinal.lift_eq_natCast_iff.mp ht
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.mp (hs.cardinalMk_eq_trdeg.trans he)
  obtain ⟨alg, _, frac, _⟩ := basis_polynomial_presentation hs
  let _ : StrongNormalizationMonoid (MvPolynomial s k) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  have : FiniteDimensional R M := finite_over_basis hs
  refine finiteRank_descendedNorm_of_basis hs a ha ?_
  filter_upwards [cofinite_matched_units_comp (M := M) (F := F) (k := k) φ ih hK hL R
    e.symm b] with q hq
  intro V hV
  obtain ⟨U, hU, N, hb⟩ := hq V hV
  rw [← hU]
  exact hu N hb

end Nyll.NeukirchUchida.Positive
