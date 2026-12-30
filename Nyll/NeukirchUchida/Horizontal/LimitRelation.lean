/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Limit
public import Nyll.NeukirchUchida.Horizontal.ResidueExtension

/-! # Lifting and specializing algebraic relations in residue fields -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing Filter Polynomial

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

theorem finite_relation {x : L} : IsAlgebraic F x ↔
    ∃ (n : ℕ) (a : Fin n → F), (∃ i, a i ≠ 0) ∧ ∑ i, algebraMap F L (a i) * x ^ i.val = 0 := by
  constructor
  · rintro ⟨p, hp, he⟩
    refine ⟨p.natDegree + 1, fun i ↦ p.coeff i.val, ⟨⟨p.natDegree, Nat.lt_succ_self _⟩,
      leadingCoeff_ne_zero.mpr hp⟩, ?_⟩
    rw [aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at he
    simpa only [Algebra.smul_def] using he
  rintro ⟨n, a, ⟨i, hi⟩, he⟩
  refine ⟨∑ j, C (a j) * X ^ j.val, ?_, ?_⟩
  · intro hz
    have h := congrArg (fun p : F[X] ↦ p.coeff i.val) hz
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, coeff_zero] at h
    exact hi h
  simpa only [map_sum, map_mul, map_pow, aeval_C, aeval_X] using he

variable (F) (W : ValuationSubring L)

local notation "T" => W.comap (algebraMap F L)

theorem reduction_sum {n : ℕ} (a : Fin n → T) (x : W) :
    (∑ i, algebraMap (ResidueField T) (ResidueField W) (residue T (a i)) *
      (residue W x) ^ i.val = 0) ↔
    (∑ i, algebraMap F L (a i) * (x : L) ^ i.val) ∈ W.nonunits := by
  let t : W := ∑ i, W.comapHom (algebraMap F L) (a i) * x ^ i.val
  have he : (t : L) = ∑ i, algebraMap F L (a i) * (x : L) ^ i.val := by
    change W.subtype t = _
    simp only [t, map_sum, map_mul, map_pow]
    rfl
  rw [← he, ValuationSubring.coe_mem_nonunits_iff, ← residue_eq_zero_iff]
  simp only [t, map_sum, map_mul, map_pow, residue_algebraMap]

/-- Algebraicity after reduction amounts to a relation with integral
coefficients, one unit coefficient, and error of strictly positive order. -/
theorem residue_algebraic_iff (x : W) :
    IsAlgebraic (ResidueField T) (residue W x) ↔
      ∃ (n : ℕ) (a : Fin n → F), (∀ i, a i ∈ T) ∧ (∃ i, (T).valuation (a i) = 1) ∧
        (∑ i, algebraMap F L (a i) * (x : L) ^ i.val) ∈ W.nonunits := by
  rw [finite_relation]
  constructor
  · rintro ⟨n, a, ⟨i, hi⟩, he⟩
    choose b hb using fun j ↦ residue_surjective (a j)
    simp_rw [← hb] at hi he
    exact ⟨n, fun j ↦ b j, fun j ↦ (b j).property,
      ⟨i, ((T).valuation_eq_one_iff _).mp ((residue_ne_zero_iff_isUnit _).mp hi)⟩,
      (reduction_sum F W b x).mp he⟩
  rintro ⟨n, a, ha, ⟨i, hi⟩, he⟩
  let b (j) : T := ⟨a j, ha j⟩
  exact ⟨n, fun j ↦ residue T (b j),
    ⟨i, (residue_ne_zero_iff_isUnit _).mpr (((T).valuation_eq_one_iff _).mpr hi)⟩,
    (reduction_sum F W b x).mpr he⟩

variable {W} {ι : Type*} {u : Ultrafilter ι} {V : ι → ValuationSubring L}

/-- A finite relation at the limiting residue field persists on the family.
The coefficient fields at the individual places may vary. -/
theorem eventual_algebraic_residue {x : L} (hx : x ∈ limitRing u V)
    (h : IsAlgebraic (ResidueField ((limitRing u V).comap (algebraMap F L)))
      (residue (limitRing u V) ⟨x, hx⟩)) :
    ∀ᶠ i in u, ∃ hi : x ∈ V i, IsAlgebraic (ResidueField ((V i).comap (algebraMap F L)))
      (residue (V i) ⟨x, hi⟩) := by
  obtain ⟨n, a, ha, ⟨j, hj⟩, he⟩ := (residue_algebraic_iff F _ _).mp h
  let T' (i) := (V i).comap (algebraMap F L)
  have hc : ∀ᶠ i in u, ∀ b, a b ∈ T' i := eventually_all.mpr ha
  have h₀ : a j ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hj
    exact zero_ne_one hj
  have hu := limit_unit (u := u) (V := T') (x := Units.mk0 _ h₀) hj
  filter_upwards [show ∀ᶠ i in u, x ∈ V i from hx, hc, hu, limit_nonunit he] with i hi hi' h₁ h₂
  exact ⟨hi, (residue_algebraic_iff F _ _).mpr ⟨n, a, hi', ⟨j, h₁⟩, h₂⟩⟩

end Nyll.NeukirchUchida.Horizontal
