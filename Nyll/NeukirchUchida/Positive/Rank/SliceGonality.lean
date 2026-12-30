/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.PrimeResidueDegree
public import Nyll.NeukirchUchida.Positive.Rank.Divisorial
public import Nyll.NeukirchUchida.Rigid.GaussBound
public import Nyll.NeukirchUchida.Horizontal.LimitGonality
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.ShearDegree
public import Mathlib.Algebra.Algebra.ZMod

/-! # Relative gonality at a prescribed algebraic specialization -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing IntermediateField Module AlgebraicCurve
open scoped Horizontal
open Horizontal (fiberConstants)

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {U : ValuationSubring A}

/-- If a nonconstant coefficient reduces to an algebraic constant,
the restricted valuation on the coefficient field is nontrivial. -/
theorem nontrivial_of_constant_value {k : Type*} [Field k] [Algebra k K] [Algebra k A]
    [IsScalarTower k K A] {F : IntermediateField k K} {t : K} (ht : Transcendental k t)
    (hf : t ∈ F) {c : algebraicClosure k A}
    (hc : algebraMap K A t - (c : A) ∈ U.nonunits) :
    (U.comap (algebraMap K A)).comap (algebraMap F K) ≠ ⊤ := by
  let _ : Algebra F A := ((algebraMap K A).comp (algebraMap F K)).toAlgebra
  have tower := IsScalarTower.of_algebraMap_eq (R := k) (S := ↥F) (A := A)
    fun x ↦ IsScalarTower.algebraMap_apply k K A x
  intro h
  have : U.valuation.IsTrivialOn F := Valuation.IsTrivialOn.of_le_one _ fun x ↦ by
    apply (U.valuation_le_one_iff _).mpr
    change x ∈ (U.comap (algebraMap K A)).comap (algebraMap F K)
    rw [h]
    exact ValuationSubring.mem_top _
  have ha := mem_algebraicClosure_iff.mp c.property
  have hn : algebraMap K A t - (c : A) ≠ 0 := sub_ne_zero.mpr fun he ↦
    ((transcendental_algebraMap_iff (algebraMap K A).injective).mpr ht) (he.symm ▸ ha)
  have hx : IsAlgebraic F (algebraMap K A t) := isAlgebraic_algebraMap (A := A) (⟨t, hf⟩ : F)
  exact Valuation.transcendental_of_ne_one F _ hn (U.mem_nonunits_iff.mp hc).ne
    (hx.sub (ha.tower_top F))

variable {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) A]

/-- A coefficient field of the residue dimension containing a
specialized coordinate gives a relative gonality bound. -/
theorem slice_gonality (hd : Algebra.trdeg (ZMod p) K = ↑(d + 1))
    (hu : IsDivisorial (ZMod p) (U.comap (algebraMap K A)))
    {F : IntermediateField (ZMod p) K} (hF : Algebra.trdeg (ZMod p) F ≤ d)
    {t : K} (ht : Transcendental (ZMod p) t) (hf : t ∈ F)
    {c : algebraicClosure (ZMod p) A} (hc : algebraMap K A t - (c : A) ∈ U.nonunits)
    (x : K) [FiniteDimensional F⟮x⟯ K] :
    let V := U.comap (algebraMap K A)
    ∃ z : ResidueField V, Transcendental (fiberConstants F V) z ∧
      FiniteDimensional (fiberConstants F V)⟮z⟯ (ResidueField V) ∧
      finrank (fiberConstants F V)⟮z⟯ (ResidueField V) ≤ finrank F⟮x⟯ K := by
  have : IsScalarTower (ZMod p) K A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : FinTrdeg (ZMod p) F :=
    finTrdeg_iff_trdeg.mpr (hF.trans_lt Cardinal.natCast_lt_aleph0)
  obtain ⟨j, _, hV⟩ := hu.residue hd
  have hn := nontrivial_of_constant_value ht hf hc
  have hr := residue_transcendental_prime p F _ hn (hF.trans_eq hV.symm)
  exact Rigid.residue_gonality_of_transcendental (F := F) x _ hr

/-- Along all polynomial shears of the chosen basis, one uniform
degree bound works for every exponent and every constant value. -/
theorem sheared_gonality [Algebra.EssFiniteType (ZMod p) K]
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2 : ℕ)) {t : K} {x : Fin (d + 1) → K}
    (h : IsTranscendenceBasis (ZMod p) (Fin.cons t x : Fin (d + 2) → K)) :
    ∃ (F : ℕ → IntermediateField (ZMod p) K) (m : ℕ),
      ∀ (n : ℕ) (c : algebraicClosure (ZMod p) A) (U : ValuationSubring A),
        IsDivisorial (ZMod p) (U.comap (algebraMap K A)) →
        algebraMap K A (t - x 0 ^ n) - (c : A) ∈ U.nonunits →
        let V := U.comap (algebraMap K A)
        ∃ z : ResidueField V, Transcendental (fiberConstants (F n) V) z ∧
          FiniteDimensional (fiberConstants (F n) V)⟮z⟯ (ResidueField V) ∧
          finrank (fiberConstants (F n) V)⟮z⟯ (ResidueField V) ≤ m := by
  choose F hF hf ht hfin he using shear_degree h
  refine ⟨F, finrank (adjoin (ZMod p) (insert t (Set.range x))) K, fun n c U hu hc ↦ ?_⟩
  have := hfin n
  rw [← he n]
  exact slice_gonality (d := d + 1) hd hu (hF n) (ht n) (hf n) hc (x 0)

end Nyll.NeukirchUchida.Positive
