/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineIsomParameter
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Spreading genuine generic parameter points -/

@[expose] public section

noncomputable section

universe u

open MvPolynomial
open scoped BigOperators

namespace AnabelianGeometry.WeightFiltration

/-- A finite family of solutions of the actual affine parameter equations over
the fraction field extends to one principal open. The coordinate functions
and all their equations are preserved. -/
theorem exists_away_markedParameterSolutions_of_finite_family
    {R K I V E : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Finite I] [Finite V]
    (equations : E → MvPolynomial V R) (points : I → V → K)
    (hPoints : ∀ i e, aeval (points i) (equations e) = 0) :
    ∃ r : R, r ≠ 0 ∧
      ∃ (toGeneric : Localization.Away r →ₐ[R] K) (sections : I → V → Localization.Away r),
        (∀ i v, toGeneric (sections i v) = points i v) ∧
        ∀ i e, aeval (sections i) (equations e) = 0 := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype V := Fintype.ofFinite V
  choose numerator denominator hDenominator hFractions using
    (fun (z : I × V) => IsFractionRing.div_surjective R (points z.1 z.2))
  let r : R := ∏ z : I × V, denominator z
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ =>
    nonZeroDivisors.ne_zero (hDenominator z)
  let A := Localization.Away r
  have hUnit : IsUnit (algebraMap R K r) :=
    ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr).isUnit
  let toGeneric : A →ₐ[R] K := IsLocalization.Away.liftAlgHom
    (S := A) (f := Algebra.ofId R K) r hUnit
  have hToGeneric : Function.Injective toGeneric := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq
      (M := Submonoid.powers r) toGeneric.toRingHom).mpr
    intro a b
    constructor
    · exact congrArg toGeneric
    · intro he
      apply congrArg (algebraMap R A)
      apply IsFractionRing.injective R K
      change toGeneric (algebraMap R A a) = toGeneric (algebraMap R A b) at he
      simpa only [AlgHom.commutes] using he
  have hUnitDenominator (z : I × V) : IsUnit (algebraMap R A (denominator z)) :=
    IsLocalization.Away.isUnit_of_dvd r
      (Finset.dvd_prod_of_mem denominator (Finset.mem_univ z))
  let coord (z : I × V) : A := algebraMap R A (numerator z) * ↑((hUnitDenominator z).unit⁻¹)
  have hCoord (z : I × V) :
      coord z * algebraMap R A (denominator z) = algebraMap R A (numerator z) := by
    change algebraMap R A (numerator z) * ↑((hUnitDenominator z).unit⁻¹) *
      algebraMap R A (denominator z) = algebraMap R A (numerator z)
    rw [mul_assoc, (hUnitDenominator z).val_inv_mul, mul_one]
  have hValue (z : I × V) : toGeneric (coord z) = points z.1 z.2 := by
    have hb : algebraMap R K (denominator z) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
        (nonZeroDivisors.ne_zero (hDenominator z))
    rw [← hFractions z, eq_div_iff hb, ← toGeneric.commutes (denominator z)]
    calc
      toGeneric (coord z) * toGeneric (algebraMap R A (denominator z)) =
          toGeneric (coord z * algebraMap R A (denominator z)) := (map_mul toGeneric _ _).symm
      _ = toGeneric (algebraMap R A (numerator z)) := congrArg toGeneric (hCoord z)
      _ = algebraMap R K (numerator z) := toGeneric.commutes (numerator z)
  let sections (i : I) (v : V) : A := coord (i, v)
  refine ⟨r, hr, toGeneric, sections, fun i v => hValue (i, v), ?_⟩
  intro i e
  have hEval : toGeneric.comp (aeval (sections i)) = aeval (points i) := by
    apply MvPolynomial.algHom_ext
    intro v
    simpa only [AlgHom.comp_apply, aeval_X] using hValue (i, v)
  apply hToGeneric
  exact (DFunLike.congr_fun hEval (equations e)).trans
    ((hPoints i e).trans (map_zero toGeneric).symm)

/-- The finite family of generic algebra points of the actual parameter ring
extends to actual sections of the same affine equations after localization. -/
theorem exists_away_markedParameterPoints_of_finite_family
    {R K I V E : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Finite I] [Finite V]
    (equations : E → MvPolynomial V R) :
    let D := MvPolynomial V R ⧸ markedIsomEquationIdeal equations
    ∀ points : I → D →ₐ[R] K, ∃ r : R, r ≠ 0 ∧
      ∃ (toGeneric : Localization.Away r →ₐ[R] K) (sections : I → D →ₐ[R] Localization.Away r),
        ∀ i, toGeneric.comp (sections i) = points i := by
  intro D points
  let genericCoords := markedIsomQuotientAlgHomEquiv equations K
  let tuples (i : I) := (genericCoords (points i)).val
  obtain ⟨r, hr, toGeneric, localizedTuples, hCoordinates, hEquations⟩ :=
    exists_away_markedParameterSolutions_of_finite_family equations tuples
      (fun i => (genericCoords (points i)).property)
  let localCoords := markedIsomQuotientAlgHomEquiv equations (Localization.Away r)
  let sections (i : I) : D →ₐ[R] Localization.Away r :=
    localCoords.symm ⟨localizedTuples i, hEquations i⟩
  refine ⟨r, hr, toGeneric, sections, fun i => genericCoords.injective (Subtype.ext ?_)⟩
  funext v
  let z : D := Ideal.Quotient.mkₐ R (markedIsomEquationIdeal equations) (X v)
  change toGeneric (sections i z) = tuples i v
  have hz : sections i z = localizedTuples i v :=
    congrArg (fun t => t.val v) (localCoords.apply_symm_apply ⟨localizedTuples i, hEquations i⟩)
  rw [hz]
  exact hCoordinates i v

/-- Every point in a finite family of points of a finite-type coefficient
algebra extends over one principal localization. -/
theorem exists_away_finiteTypeAlgHom_of_finite_family
    {R K D I : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [CommRing D] [Algebra R D] [Algebra.FiniteType R D] [Finite I]
    (points : I → D →ₐ[R] K) :
    ∃ r : R, r ≠ 0 ∧
      ∃ (toGeneric : Localization.Away r →ₐ[R] K) (sections : I → D →ₐ[R] Localization.Away r),
        ∀ i, toGeneric.comp (sections i) = points i := by
  obtain ⟨n, e₀, he₀⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R D)
  let V := ULift.{u} (Fin n)
  let a := MvPolynomial.renameEquiv R (Equiv.ulift : V ≃ Fin n)
  let e := e₀.comp a.toAlgHom
  have he : Function.Surjective e := he₀.comp a.surjective
  let x (i : I) (v : V) := points i (e (X v))
  have hEval (i : I) : (aeval (x i) : MvPolynomial V R →ₐ[R] K) = (points i).comp e :=
    MvPolynomial.algHom_ext fun v => aeval_X (x i) v
  let J := RingHom.ker e.toRingHom
  have hEq (i : I) (p : J) : aeval (x i) p.val = 0 := by
    have hz : e p.val = 0 := RingHom.mem_ker.mp p.property
    rw [hEval, AlgHom.comp_apply, hz, map_zero]
  obtain ⟨r, hr, toGeneric, coordinates, hCoordinates, hEquations⟩ :=
    exists_away_markedParameterSolutions_of_finite_family (fun p : J => p.val) x hEq
  let S := Localization.Away r
  let f (i : I) : MvPolynomial V R →ₐ[R] S := aeval (coordinates i)
  let hKer (i : I) : J ≤ RingHom.ker (f i).toRingHom :=
    fun _ hp => RingHom.mem_ker.mpr (hEquations i ⟨_, hp⟩)
  let s (i : I) := AlgHom.liftOfSurjective e he (f i) (hKer i)
  have hAeval (i : I) : toGeneric.comp (f i) = (points i).comp e := by
    apply MvPolynomial.algHom_ext
    intro v
    change toGeneric (aeval (coordinates i) (X v)) = x i v
    rw [aeval_X]
    exact hCoordinates i v
  refine ⟨r, hr, toGeneric, s, fun i => ?_⟩
  apply AlgHom.ext
  intro z
  obtain ⟨y, rfl⟩ := he z
  rw [AlgHom.comp_apply, show s i (e y) = f i y from
    AlgHom.liftOfSurjective_apply e he (f i) (hKer i) y]
  exact DFunLike.congr_fun (hAeval i) y

end AnabelianGeometry.WeightFiltration
