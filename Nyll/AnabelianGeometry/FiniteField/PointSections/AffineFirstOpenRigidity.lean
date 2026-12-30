/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.OriginalOpenPointFillingFixed
public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian
public import Nyll.ProCGroups.GroupTheory.MarkedHomOpenRigidity
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Mathlib.Data.Fintype.EquivFin

/-!
# Original affine first maps are determined on one open subgroup

Positive Frobenius fixed vanishing is supplied by the actual affine curve,
including its wild geometric abelianization. A comparison obtained on a
finite covering subgroup therefore extends to the original full first map.
A single full inner correction on that subgroup extends unchanged; it is
not asserted to be geometric unless its arithmetic label is already trivial.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian AlgebraicGeometry.SmoothProperCurve

namespace AnabelianGeometry.FiniteField

variable {k κ : Type} [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsAlgClosure k κ] [IsAlgClosed κ]
  {C X : Scheme} (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (i : X ⟶ C) [IsOpenImmersion i]
  [IsIntegral X] [IsNormalIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  [QuasiCompact (i ≫ c)] [QuasiSeparated (i ≫ c)]
  [IsAffine (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
  [IsIntegral (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
  [IsNormalIntegral (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
  [CompactSpace (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
  (p : ℕ) [Fact p.Prime] [CharP κ p]
  (K Ω : Type) [Field K] [Field Ω]
  [Algebra k K] [Algebra k Ω] [Algebra K Ω] [Algebra κ Ω]
  [IsScalarTower k K Ω] [IsScalarTower k κ Ω]
  [IsSepClosure K Ω] [IsSepClosed Ω]
  (g : Spec (.of K) ⟶ X) [IsDominant g] [IsPreimmersion g]
  (hg : g ≫ (i ≫ c) = ξ k K)

local notation "πX" => arithmeticFundamentalGroupHom k κ (i ≫ c) (ξ K Ω ≫ g)
local notation "A" => ArithmeticFirstQuotient
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πX))
local notation "ρ" => arithmeticFirstProjection πX

variable {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  (π : P →* Gal(κ/k)) (hπ : Function.Surjective π)
  (e f : P →* ArithmeticFirstQuotient
    (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
      (arithmeticFundamentalGroupHom k κ (i ≫ c) (ξ K Ω ≫ g)))))
  (he : ∀ x, arithmeticFirstProjection
    (arithmeticFundamentalGroupHom k κ (i ≫ c) (ξ K Ω ≫ g)) (e x) = π x)
  (hf : ∀ x, arithmeticFirstProjection
    (arithmeticFundamentalGroupHom k κ (i ≫ c) (ξ K Ω ≫ g)) (f x) = π x)
  (U : OpenSubgroup P)

include p hg hπ he hf in
/-- Two marked maps into the actual affine arithmetic first quotient agree
everywhere if they agree on one open arithmetic subgroup. Fixed vanishing
is proved for the original curve, rather than imposed as a new premise. -/
theorem originalAffineFirstHoms_eq_of_agreeOnOpen
    (hU : ∀ x : P, x ∈ U → e x = f x) : e = f := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨t, ht⟩ := hπ (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
  apply ProCGroups.markedHoms_eq_of_agreeOnOpen_of_fixedKernelPowers
    π (ContinuousMonoidHom.toMonoidHom ρ) e f he hf
      (FiniteField.frobeniusAlgEquivOfAlgebraic k κ) t ht
      (fun n hn => originalAffineArithmeticFirstKernel_frobenius_fixed_eq_one
        c i p K Ω g hg n hn) U hU

include p hg hπ he hf in
/-- A full inner comparison on one finite-cover subgroup extends with the
same conjugator to the whole original first map. Finite-field marking is
preserved by full conjugation, without asserting a geometric correction. -/
theorem originalAffineFirstHoms_inner_of_agreeOnOpen
    (d : A) (hU : ∀ x : P, x ∈ U → f x = d * e x * d⁻¹) :
    ∀ x : P, f x = d * e x * d⁻¹ := by
  let e' : P →* A := (MulAut.conj d).toMonoidHom.comp e
  have he' (x : P) : ρ (e' x) = π x := by
    change ρ (d * e x * d⁻¹) = π x
    rw [map_mul, map_mul, map_inv, he]
    exact GaloisCohomology.galois_conjugation_eq_of_finite_base k κ (ρ d) (π x)
  have hEq : e' = f := originalAffineFirstHoms_eq_of_agreeOnOpen
    c i p K Ω g hg π hπ e' f he' hf U (fun x hx => (hU x hx).symm)
  intro x
  exact (DFunLike.congr_fun hEq x).symm

end AnabelianGeometry.FiniteField
