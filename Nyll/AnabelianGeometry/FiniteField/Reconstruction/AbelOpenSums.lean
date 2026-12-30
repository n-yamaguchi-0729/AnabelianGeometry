/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDivisorTransport

/-! # Transporting effective divisors supported on the open curves -/

public section

namespace AlgebraicCurve.Divisor

variable {K F L α : Type*} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F]
  [Field L] [Algebra K L] [IsCurveOver K L]

/-- Repetitions in an ordered tuple contribute with their multiplicities. -/
theorem degree_sum_geometric_points {n : ℕ} (v : Fin n → Place K F) :
    degree (∑ i, Finsupp.single (v i) 1) = n := by
  rw [map_sum]
  simp only [degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable [Nonempty α] (x : α → Place K F) (y : α → Place K L)

/-- Reindexing on the open supports alone preserves degree and total Abel sum. -/
theorem exists_lift_open_effective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (a : Place K F → A) (b : Place K L → B) (φ : A ≃+ B)
    (hφ : ∀ i, φ (a (x i)) = b (y i)) (E : Divisor K L)
    (he : 0 ≤ E) (ho : ∀ v, v ∉ Set.range y → E v = 0) :
    ∃ D : Divisor K F, 0 ≤ D ∧ (∀ u, u ∉ Set.range x → D u = 0) ∧
      D.degree = E.degree ∧ φ (evaluation a D) = evaluation b E := by
  let f := Function.invFun y
  have hf (v : Place K L) (hv : v ∈ E.support) : y (f v) = v := by
    apply Function.invFun_eq
    by_contra hn
    exact Finsupp.mem_support_iff.mp hv (ho v hn)
  have hsum : ∑ v ∈ E.support, Finsupp.single v (E v) = E := Finsupp.sum_single E
  refine ⟨∑ v ∈ E.support, Finsupp.single (x (f v)) (E v), ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun v _ => Finsupp.single_nonneg.mpr (he v)
  · intro u hu
    rw [sum_apply]
    exact Finset.sum_eq_zero fun v _ =>
      Finsupp.single_eq_of_ne (fun e => hu ⟨f v, e.symm⟩)
  · refine Eq.trans ?_ (congrArg degree hsum)
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [degree_single, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
      IsCurveOver.deg_eq_one_of_isAlgClosed]
  · refine Eq.trans ?_ (congrArg (evaluation b) hsum)
    rw [map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [evaluation_single, evaluation_single, map_zsmul, hφ, hf v hv]

variable (m : Modulus K F) (n : Modulus K L)
  (p : Place K F) (hp : m p = 0) (q : Place K L) (hq : n q = 0)

local notation "a₁" => m.classAbel p hp (IsCurveOver.deg_eq_one_of_isAlgClosed p)
local notation "a₂" => n.classAbel q hq (IsCurveOver.deg_eq_one_of_isAlgClosed q)

/-- If two divisor classes of the same degree correspond, an effective
representative supported on the second open curve gives one on the first. -/
theorem exists_open_representative_of_classAbel (hm : m = 0) (hn : n = 0)
    (φ : m.ClassGroupZero ≃+ n.ClassGroupZero)
    (hφ : ∀ i, φ (a₁ (x i)) = a₂ (y i))
    (A : Divisor K F) (B : Divisor K L) (hd : A.degree = B.degree)
    (hab : φ (evaluation a₁ A) = evaluation a₂ B) (E : Divisor K L)
    (he : E ∈ completeLinearSystem B) (ho : ∀ v, v ∉ Set.range y → E v = 0) :
    ∃ D ∈ completeLinearSystem A, ∀ u, u ∉ Set.range x → D u = 0 := by
  obtain ⟨D, hd', ho', hdeg, hsum⟩ := exists_lift_open_effective x y a₁ a₂ φ hφ E he.1 ho
  have h := (n.isPrincipal_iff_degree_and_classAbel hn q hq
    (IsCurveOver.deg_eq_one_of_isAlgClosed q) _).mp he.2
  refine ⟨D, ⟨hd', ?_⟩, ho'⟩
  rw [m.isPrincipal_iff_degree_and_classAbel hm p hp
    (IsCurveOver.deg_eq_one_of_isAlgClosed p)]
  constructor
  · rw [map_sub, hd, hdeg, ← map_sub]
    exact h.1
  · apply φ.injective
    rw [map_sub, map_sub, hsum, hab, ← map_sub, map_zero]
    exact h.2

end AlgebraicCurve.Divisor
