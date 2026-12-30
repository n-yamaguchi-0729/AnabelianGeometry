/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AdicH0Comparison
public import Nyll.JacobianVarieties.Kummer.FixedPointFreeTrace
public import Nyll.JacobianVarieties.Kummer.ProperCurveCohomologyTrace

/-!
# Periodic points on proper curves

For an invertible element of a finite-dimensional algebra, the positive
powers span the identity. Applied to the three pullbacks on cohomology,
this implies that vanishing of all positive Lefschetz numbers forces the
Euler characteristic to vanish.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve NeronModelInfra
open EtaleCohomology.Classical

namespace AlgebraicCurve.CurveModel

universe u

private theorem linearMap_one_eq_zero_of_positive_powers
    {k A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    (f : A →ₗ[k] k) (a b : A) (hba : b * a = 1)
    (h : ∀ n : ℕ, f (a ^ (n + 1)) = 0) : f 1 = 0 := by
  let S := Submodule.span k (Set.range fun n : ℕ => a ^ (n + 1))
  let T := LinearMap.mulLeft k a
  have hT : S ≤ S.comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    change a * a ^ (n + 1) ∈ S
    exact Submodule.subset_span ⟨n + 1, pow_succ' a (n + 1)⟩
  have hI : Function.Injective T := by
    intro x y he
    change a * x = a * y at he
    have e := congrArg (b * ·) he
    rwa [← mul_assoc, ← mul_assoc, hba, one_mul, one_mul] at e
  have hi : Function.Injective (T.restrict (p := S) (q := S) fun _ hx => hT hx) :=
    fun _ _ hxy => Subtype.ext (hI (congrArg Subtype.val hxy))
  have ha : a ∈ S := Submodule.subset_span ⟨0, pow_one a⟩
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hi ⟨a, ha⟩
  have hx' : T x.val = a := congrArg Subtype.val hx
  have e : x.val = 1 := hI (hx'.trans (mul_one a).symm)
  have hS : S ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact h n
  exact LinearMap.mem_ker.mp (hS (e ▸ x.property : (1 : A) ∈ S))

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] (M : CurveModel K F)
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))

include hℓ

/-- A positive iterate of every automorphism fixes a rational point in genus at least two. -/
theorem exists_periodicPoint_of_two_le_genusFF
    (hg : 2 ≤ genusFF K F) (v : Aut M.C) (hv : v.asIso.hom ≫ M.toBase = M.toBase) :
    ∃ n : ℕ, 0 < n ∧ ∃ ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase,
      ε.val ≫ (v ^ n).asIso.hom = ε.val := by
  have : FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ M.C 0) :=
    finiteDimensional_rationalEllAdicH0 M.C ℓ
  have : FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ M.C 1) :=
    M.finiteDimensional_rationalEllAdicH1 ℓ hℓ
  have : FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ M.C 2) :=
    M.nativeRationalEllAdicH2_finiteDimensional ℓ hℓ
  let E := fun i : ℕ => Module.End ℚ_[ℓ] (rationalEllAdicCohomology ℓ M.C i)
  let A := E 0 × E 1 × E 2
  let t := fun i : ℕ => LinearMap.trace ℚ_[ℓ] (rationalEllAdicCohomology ℓ M.C i)
  let f : A →ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
    (t 0).coprod ((-(t 1)).coprod (t 2))
  let P := fun w : M.C ⟶ M.C =>
    (rationalEllAdicCohomologyPullback ℓ w 0, rationalEllAdicCohomologyPullback ℓ w 1,
      rationalEllAdicCohomologyPullback ℓ w 2)
  have hba : P v.asIso.inv * P v.asIso.hom = 1 := by
    have hmul (i : ℕ) :
        rationalEllAdicCohomologyPullback ℓ v.asIso.inv i *
          rationalEllAdicCohomologyPullback ℓ v.asIso.hom i = 1 := by
      rw [← rationalEllAdicCohomologyPullback_comp_end, v.asIso.inv_hom_id,
        rationalEllAdicCohomologyPullback_id]
    exact Prod.ext (hmul 0) (Prod.ext (hmul 1) (hmul 2))
  by_contra hn
  have h : ∀ n : ℕ, f (P v.asIso.hom ^ (n + 1)) = 0 := by
    intro n
    have hbase : ∀ m : ℕ, (v ^ m).asIso.hom ≫ M.toBase = M.toBase := by
      intro m
      induction m with
      | zero => exact Category.id_comp M.toBase
      | succ m ih =>
        rw [pow_succ, Aut.mul_asIso, Iso.trans_hom, Category.assoc, ih, hv]
    have hfree : ∀ ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase,
        ε.val ≫ (v ^ (n + 1)).asIso.hom ≠ ε.val :=
      fun ε hε => hn ⟨n + 1, Nat.succ_pos n, ε, hε⟩
    have hpow (i m : ℕ) : rationalEllAdicCohomologyPullback ℓ v.asIso.hom i ^ m =
        rationalEllAdicCohomologyPullback ℓ (v ^ m).asIso.hom i := by
      rw [rationalEllAdicCohomologyPullback_pow]
      change rationalEllAdicCohomologyPullback ℓ ((Aut.toEnd v) ^ m).asHom i = _
      rw [← map_pow]
      rfl
    change t 0 (rationalEllAdicCohomologyPullback ℓ v.asIso.hom 0 ^ (n + 1)) +
        (-t 1 (rationalEllAdicCohomologyPullback ℓ v.asIso.hom 1 ^ (n + 1)) +
          t 2 (rationalEllAdicCohomologyPullback ℓ v.asIso.hom 2 ^ (n + 1))) = 0
    rw [hpow, hpow, hpow, ← add_assoc, ← sub_eq_add_neg]
    exact M.alternatingTrace_eq_zero_of_fixedPointFree ℓ hℓ _ (hbase _) hfree
  have hχ := linearMap_one_eq_zero_of_positive_powers f _ _ hba h
  change t 0 1 + (-t 1 1 + t 2 1) = 0 at hχ
  dsimp only [t] at hχ
  rw [← add_assoc, ← sub_eq_add_neg, LinearMap.trace_one, LinearMap.trace_one,
    LinearMap.trace_one, finrank_rationalEllAdicH0,
    M.finrank_rationalEllAdicH1_eq_two_mul_genusFF ℓ hℓ,
    M.nativeRationalEllAdicH2_finrank ℓ hℓ, Nat.cast_one, sub_add_eq_add_sub,
    sub_eq_zero] at hχ
  have hnum : 2 = 2 * genusFF K F := by
    apply Nat.cast_injective (R := ℚ_[ℓ])
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]
    exact hχ
  omega

end AlgebraicCurve.CurveModel
