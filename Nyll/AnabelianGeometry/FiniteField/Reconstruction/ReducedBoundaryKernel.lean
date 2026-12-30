/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Nyll.JacobianVarieties.Generalized.TwoPoints

/-!
# The group of a reduced boundary over an algebraic closure

The kernel of the forgetful map to Pic⁰ is a quotient of scalar units at
the omitted places. It is divisible and every element has finite order
prime to the characteristic when the ground field is algebraic over a
finite field. This includes the trivial kernels for zero or one mark.
-/

public section

noncomputable section

namespace AlgebraicCurve.Modulus

private theorem primeToTorsion_scalarTuple
    (k : Type*) [Field k] [Finite k] {K : Type*} [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] {ι : Type*} [Finite ι] (a : ι → Kˣ) :
    ∃ n : ℕ+, IsUnit ((n : ℕ) : k) ∧ a ^ (n : ℕ) = 1 := by
  let S := Set.range fun i => (a i : K)
  have : Finite S := Set.finite_range _
  let E := IntermediateField.adjoin k S
  have : FiniteDimensional k E :=
    IntermediateField.finiteDimensional_adjoin fun z _ => IsAlgebraic.isIntegral
      (Algebra.IsAlgebraic.isAlgebraic (R := k) z)
  have : Finite E := Module.finite_of_finite k
  let : Fintype E := Fintype.ofFinite E
  have hq : 1 < Fintype.card E := Fintype.one_lt_card
  refine ⟨⟨Fintype.card E - 1, Nat.sub_pos_of_lt hq⟩, ?_, ?_⟩
  · have h : (Fintype.card E : k) = 0 := by
      apply (algebraMap k E).injective
      rw [map_natCast, map_zero, Nat.cast_card_eq_zero]
    change IsUnit ((↑(Fintype.card E - 1)) : k)
    rw [Nat.cast_sub hq.le, h, Nat.cast_one, zero_sub]
    exact isUnit_one.neg
  · funext i
    apply Units.ext
    let z : E := ⟨(a i : K), IntermediateField.subset_adjoin k S
      (show (a i : K) ∈ S from ⟨i, rfl⟩)⟩
    have hz : z ≠ 0 := fun h => (a i).ne_zero (congrArg Subtype.val h)
    have he := congrArg E.val (FiniteField.pow_card_sub_one_eq_one z hz)
    rw [map_pow, map_one] at he
    exact he

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] (m : Modulus K F) (h : ∀ v, m v ≠ 0 → m v = 1)

include h

/-- For a reduced modulus the local unit group is a product of copies of
the multiplicative group of the coefficient field. -/
def reducedLocalJetEquiv :
    ({v : Place K F // m v ≠ 0} → Kˣ) ≃* m.LocalJetUnits :=
  MulEquiv.piCongrRight fun v => v.val.reducedJetScalarEquiv (m v.val)
    (h v.val v.property)
      (v.val.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v.val))

/-- The group lost by forgetting the reduced modulus is divisible. -/
theorem toPic0_ker_nsmul_surjective (n : ℕ+) :
    Function.Surjective fun x : m.toPic0.ker => (n : ℕ) • x := by
  intro x
  obtain ⟨q, hq⟩ := m.jetBoundaryToKernel_surjective (Multiplicative.ofAdd x)
  obtain ⟨a, rfl⟩ := (m.reducedLocalJetEquiv h).surjective q
  have ht (i : {v : Place K F // m v ≠ 0}) : ∃ u : Kˣ, u ^ (n : ℕ) = a i := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a i : K) n.property
    have hne : z ≠ 0 := fun he => (a i).ne_zero
      (hz.symm.trans (by
        rw [he]
        exact zero_pow n.ne_zero))
    exact ⟨Units.mk0 z hne, Units.ext hz⟩
  choose b hb using ht
  refine ⟨(m.jetBoundaryToKernel (m.reducedLocalJetEquiv h b)).toAdd, ?_⟩
  apply Multiplicative.ofAdd.injective
  change m.jetBoundaryToKernel (m.reducedLocalJetEquiv h b) ^ (n : ℕ) =
    Multiplicative.ofAdd x
  rw [← map_pow, ← map_pow, show b ^ (n : ℕ) = a from funext hb, hq]

/-- Every element of the reduced kernel over an algebraic extension of a
finite field is killed by an integer invertible in that finite field. -/
theorem toPic0_ker_primeToTorsion
    (k : Type*) [Field k] [Finite k] [Algebra k K] [Algebra.IsAlgebraic k K]
    (x : m.toPic0.ker) :
    ∃ n : ℕ+, IsUnit ((n : ℕ) : k) ∧ (n : ℕ) • x = 0 := by
  classical
  have : Finite {v : Place K F // m v ≠ 0} :=
    Finite.of_injective (fun v : {v : Place K F // m v ≠ 0} =>
      (⟨v.val, Finsupp.mem_support_iff.mpr v.property⟩ : ↥m.support))
        (fun _ _ e => Subtype.ext (congrArg (fun v : ↥m.support => v.val) e))
  obtain ⟨q, hq⟩ := m.jetBoundaryToKernel_surjective (Multiplicative.ofAdd x)
  obtain ⟨a, rfl⟩ := (m.reducedLocalJetEquiv h).surjective q
  obtain ⟨n, hn, ha⟩ := primeToTorsion_scalarTuple k a
  refine ⟨n, hn, ?_⟩
  apply Multiplicative.ofAdd.injective
  change Multiplicative.ofAdd x ^ (n : ℕ) = 1
  rw [← hq, ← map_pow, ← map_pow, ha, map_one, map_one]

end AlgebraicCurve.Modulus
