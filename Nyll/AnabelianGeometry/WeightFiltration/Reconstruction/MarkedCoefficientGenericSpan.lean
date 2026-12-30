/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineParameterCoefficients
public import Nyll.SchemeTheory.RingTheory.Polynomial.AlgebraMonicIrreducibleMapAlgebraicClosureHypersurfaceModel
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.Choose

/-! # Extending the actual coefficient expansions from the generic bounded space -/

@[expose] public section

noncomputable section

universe u

open MvPolynomial
open AlgebraicCurves.Foundations.FieldTheory.Proofs.SeparableHypersurfaceModel.P2mHypModel
  (exists_ne_zero_map_eq_C_mul)
open scoped BigOperators nonZeroDivisors

namespace AnabelianGeometry.WeightFiltration

/-- A finite family of functions in the span of an integral family over the
fraction field has a single denominator for all of its coordinates. -/
theorem exists_uniformDenominator_of_finite_generic_span
    {R K A A' I J : Type u} [CommRing R] [IsDomain R] [Field K]
    [CommRing A] [CommRing A'] [Algebra R K] [IsFractionRing R K]
    [Algebra R A] [Algebra R A'] [Algebra K A'] [IsScalarTower R K A']
    [Finite I] [Fintype J] (g : A →ₐ[R] A') (hg : Function.Injective g)
    (a : I → A) (b : J → A')
    (b₀ : J → A) (hb : g ∘ b₀ = b)
    (ha : ∀ i, g (a i) ∈ Submodule.span K (Set.range b)) :
    ∃ r : R, r ≠ 0 ∧ ∃ weights : I → J → R,
      ∀ i, r • a i = ∑ j, weights i j • b₀ j := by
  classical
  let : Fintype I := Fintype.ofFinite I
  choose coordinates hCoordinates using
    fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (ha i)
  choose numerator denominator hDenomMem hFraction using
    fun z : I × J => IsFractionRing.div_surjective R (coordinates z.1 z.2)
  let r := ∏ z : I × J, (denominator z : R)
  have hDenom (z : I × J) : (denominator z : R) ≠ 0 :=
    nonZeroDivisors.ne_zero (hDenomMem z)
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ => hDenom z
  have hDvd (z : I × J) : (denominator z : R) ∣ r :=
    Finset.dvd_prod_of_mem (fun z => (denominator z : R)) (Finset.mem_univ z)
  choose cofactor hFactor using hDvd
  let w (i : I) (j : J) := numerator (i, j) * cofactor (i, j)
  have hWeight (i : I) (j : J) :
      algebraMap R K (w i j) = algebraMap R K r * coordinates i j := by
    let z : I × J := (i, j)
    have hDenomK : algebraMap R K (denominator z : R) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (hDenom z)
    have hf : coordinates i j * algebraMap R K (denominator z : R) =
        algebraMap R K (numerator z) :=
      (eq_div_iff hDenomK).mp (hFraction z).symm
    change algebraMap R K (numerator z * cofactor z) = _
    calc
      algebraMap R K (numerator z * cofactor z) =
          (coordinates i j * algebraMap R K (denominator z : R)) * algebraMap R K (cofactor z) := by
        rw [map_mul, hf]
      _ = (algebraMap R K (denominator z : R) * algebraMap R K (cofactor z)) * coordinates i j := by
        ac_rfl
      _ = algebraMap R K r * coordinates i j := by rw [← map_mul, ← hFactor z]
  refine ⟨r, hr, w, fun i => hg ?_⟩
  calc
    g (r • a i) = (algebraMap R K r) • g (a i) := by rw [map_smul, IsScalarTower.algebraMap_smul K]
    _ = (algebraMap R K r) • ∑ j, coordinates i j • b j :=
      congrArg (fun x : A' => (algebraMap R K r) • x) (hCoordinates i).symm
    _ = ∑ j, (algebraMap R K (w i j)) • g (b₀ j) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul, ← hWeight i j, show g (b₀ j) = b j from congrFun hb j]
    _ = g (∑ j, w i j • b₀ j) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, IsScalarTower.algebraMap_smul K]

/-- A denominator certificate controls the span in every coefficient
algebra where that denominator becomes a unit. -/
theorem mem_span_of_uniformDenominator
    {R S A A' J : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing A']
    [Algebra R S] [Algebra R A] [Algebra R A'] [Algebra S A'] [IsScalarTower R S A']
    [Fintype J] (g : A →ₐ[R] A') (a : A) (b : J → A) (r : R)
    (hr : IsUnit (algebraMap R S r)) (w : J → R) (hw : r • a = ∑ j, w j • b j) :
    g a ∈ Submodule.span S (Set.range (g ∘ b)) := by
  let L := Submodule.span S (Set.range (g ∘ b))
  have hScaled : (algebraMap R S r) • g a ∈ L := by
    have hg := congrArg g hw
    rw [map_smul, map_sum] at hg
    rw [IsScalarTower.algebraMap_smul S, hg]
    apply L.sum_mem
    intro j _
    rw [map_smul, ← IsScalarTower.algebraMap_smul S]
    exact L.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  have hResult := L.smul_mem (↑(hr.unit⁻¹) : S) hScaled
  rwa [smul_smul, hr.val_inv_mul, one_smul] at hResult

/-- The finite supports of the actual polynomial equations admit a common
denominator for all coefficients in the generic bounded-pole span. -/
theorem exists_uniformDenominator_of_polynomialCoefficient_generic_span
    {R K A A' E V J : Type u} [CommRing R] [IsDomain R] [Field K]
    [CommRing A] [CommRing A'] [Algebra R K] [IsFractionRing R K]
    [Algebra R A] [Algebra R A'] [Algebra K A'] [IsScalarTower R K A']
    [Finite E] [Fintype J] (g : A →ₐ[R] A') (hg : Function.Injective g)
    (equations : E → MvPolynomial V A) (b : J → A)
    (hBounds : ∀ e d, g ((equations e).coeff d) ∈ Submodule.span K (Set.range (g ∘ b))) :
    ∃ r : R, r ≠ 0 ∧ ∀ e d, ∃ w : J → R, r • (equations e).coeff d = ∑ j, w j • b j := by
  classical
  let M := Σ e : E, {d // d ∈ (equations e).support}
  let coeff (e : M) : A := (equations e.1).coeff e.2.val
  obtain ⟨r, hr, w, hw⟩ := exists_uniformDenominator_of_finite_generic_span g hg coeff
    (g ∘ b) b rfl (fun e => hBounds e.1 e.2.val)
  refine ⟨r, hr, fun e d => ?_⟩
  by_cases h : d ∈ (equations e).support
  · let m : M := ⟨e, d, h⟩
    exact ⟨w m, hw m⟩
  · refine ⟨fun _ => 0, ?_⟩
    have hz := notMem_support_iff.mp h
    simp only [hz, smul_zero, zero_smul, Finset.sum_const_zero]

/-- After inverting the denominator, the scalar coefficient equations use the
specified bounded family and the actual transported algebra-valued polynomials. -/
theorem exists_markedEquationCoefficients_of_uniformDenominator
    {R S A A' E V J : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing A']
    [Algebra R S] [Algebra R A] [Algebra R A'] [Algebra S A'] [IsScalarTower R S A']
    [Fintype J] (g : A →ₐ[R] A') (equations : E → MvPolynomial V A)
    (b : J → A) (r : R) (hr : IsUnit (algebraMap R S r))
    (hw : ∀ e d, ∃ w : J → R, r • (equations e).coeff d = ∑ j, w j • b j) :
    ∃ c : MarkedIsomEquationCoefficients (R := S) (C₀ := J)
      (fun e => MvPolynomial.map g.toRingHom (equations e)), c.elements = g ∘ b := by
  apply exists_markedIsomEquationCoefficients_of_coeff_mem_span
  intro e d
  rw [MvPolynomial.coeff_map]
  obtain ⟨w, h⟩ := hw e d
  exact mem_span_of_uniformDenominator g ((equations e).coeff d) b r hr w h


private theorem aeval_map_coefficients_of_scalarTower
    {R S A B T : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    (g : A →ₐ[R] B) (a : T → A) (P : MvPolynomial T R) :
    aeval (g ∘ a) (MvPolynomial.map (algebraMap R S) P) = g (aeval a P) := by
  have h : (g.toRingHom.comp (algebraMap R A)) =
      (algebraMap S B).comp (algebraMap R S) := by
    ext r
    exact (g.commutes r).trans (IsScalarTower.algebraMap_apply R S B r)
  have he := MvPolynomial.map_aeval a g.toRingHom P
  rw [h] at he
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  exact he.symm

/-- If a normalized family generates the generic affine algebra, a single
denominator makes its literal images generate every affine base change
where the denominator is invertible. -/
theorem exists_denominator_for_aeval_surjectivity
    {R K A Aₖ J : Type*} [CommRing R] [IsDomain R] [Field K]
    [CommRing A] [CommRing Aₖ] [Algebra R K] [IsFractionRing R K]
    [Algebra R A] [Algebra R Aₖ] [Algebra K Aₖ] [IsScalarTower R K Aₖ]
    [Finite J] {n : ℕ}
    (a : Fin n → A) (b : J → A)
    (hb : Function.Surjective (aeval b : MvPolynomial J R →ₐ[R] A))
    (g : A →ₐ[R] Aₖ) (hg : Function.Injective g)
    (ha : Function.Surjective (aeval (g ∘ a) : MvPolynomial (Fin n) K →ₐ[K] Aₖ)) :
    ∃ r : R, r ≠ 0 ∧
      ∀ (S B : Type*) [CommRing S] [CommRing B]
        [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R S B],
        IsUnit (algebraMap R S r) →
        ∀ gS : A →ₐ[R] B, Algebra.adjoin S (Set.range gS) = ⊤ →
          Function.Surjective (aeval (gS ∘ a) : MvPolynomial (Fin n) S →ₐ[S] B) := by
  classical
  let : Fintype J := Fintype.ofFinite J
  choose P hP using fun j => ha (g (b j))
  choose ρ hρ p hp using fun j => exists_ne_zero_map_eq_C_mul (R := R) (P j)
  have hRel (j : J) : aeval a (p j) = ρ j • b j := by
    apply hg
    rw [← aeval_map_coefficients_of_scalarTower (S := K) g a, hp j, map_mul, aeval_C, hP,
      map_smul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply R K Aₖ]
  let r := ∏ j, ρ j
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hρ j
  refine ⟨r, hr, ?_⟩
  intro S B hS hB hRS hRB hSB hTower hrS gS hgen
  let ψ : MvPolynomial (Fin n) S →ₐ[S] B := aeval (gS ∘ a)
  have hRange (j : J) : gS (b j) ∈ ψ.range := by
    have hUnit : IsUnit (algebraMap R S (ρ j)) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem ρ (Finset.mem_univ j))) hrS
    refine ⟨C (↑(hUnit.unit⁻¹) : S) * MvPolynomial.map (algebraMap R S) (p j), ?_⟩
    have hEval : ψ (MvPolynomial.map (algebraMap R S) (p j)) =
        (algebraMap R S (ρ j)) • gS (b j) := by
      change aeval (gS ∘ a) (MvPolynomial.map (algebraMap R S) (p j)) = _
      rw [aeval_map_coefficients_of_scalarTower gS a, hRel, map_smul,
        IsScalarTower.algebraMap_smul S]
    change ψ (C (↑(hUnit.unit⁻¹) : S) * MvPolynomial.map (algebraMap R S) (p j)) = gS (b j)
    rw [map_mul ψ, hEval, show ψ (C (↑(hUnit.unit⁻¹) : S)) =
      algebraMap S B (↑(hUnit.unit⁻¹) : S) from aeval_C _ _]
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, hUnit.val_inv_mul, map_one, one_mul]
  have hAll : Set.range gS ⊆ ψ.range := by
    have hLe : Algebra.adjoin R (Set.range b) ≤ (ψ.range.restrictScalars R).comap gS := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      exact hRange j
    have hTop : Algebra.adjoin R (Set.range b) = ⊤ := by
      rw [← MvPolynomial.aeval_range]
      exact (AlgHom.range_eq_top (aeval b)).mpr hb
    rintro _ ⟨q, rfl⟩
    exact hLe (hTop ▸ Algebra.mem_top : q ∈ Algebra.adjoin R (Set.range b))
  exact (AlgHom.range_eq_top ψ).mp (top_unique (hgen ▸ Algebra.adjoin_le hAll))


end AnabelianGeometry.WeightFiltration
