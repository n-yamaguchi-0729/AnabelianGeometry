/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Height
public import Nyll.NeukirchUchida.Horizontal.InertiaCriterion
public import Nyll.NeukirchUchida.Horizontal.Prolongation
public import Mathlib.Algebra.Polynomial.Inductions

/-! # The order of a rational parameter at a horizontal place -/

public section

namespace Nyll.NeukirchUchida.Gonality

open AlgebraicCurve Polynomial IntermediateField

variable {k F M : Type*} [Field k] [Field F] [Field M] [Algebra k M]
    (w : Place k M)

private theorem ord_polynomial {t : M} (ht : 0 < w.ord t) (p : k[X])
    (hp : aeval t p ≠ 0) :
    w.ord t ∣ w.ord (aeval t p) ∧ 0 ≤ w.ord (aeval t p) ∧
      (p.coeff 0 = 0 → 0 < w.ord (aeval t p)) := by
  induction p using Polynomial.recOnHornerConst with
  | hC c =>
    rw [aeval_C, w.ord_algebraMap, coeff_C_zero]
    exact ⟨dvd_zero _, le_rfl, fun h ↦ (hp (by rw [h, C_0, map_zero])).elim⟩
  | ha p c h₀ _ hc ih =>
    have he : w.ord (aeval t (p + C c)) = 0 := by
      rw [map_add, aeval_C, add_comm]
      by_cases hz : aeval t p = 0
      · rw [hz, add_zero, w.ord_algebraMap]
      rw [w.ord_add_eq_of_lt ((_root_.map_ne_zero _).mpr hc) hz, w.ord_algebraMap]
      rw [w.ord_algebraMap]
      exact (ih hz).2.2 h₀
    rw [he, coeff_add, h₀, zero_add, coeff_C_zero]
    exact ⟨dvd_zero _, le_rfl, fun h ↦ (hc h).elim⟩
  | hX p _ ih =>
    rw [map_mul, aeval_X] at hp ⊢
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hp
    obtain ⟨hd, hn, -⟩ := ih h₁
    rw [w.ord_mul h₁ h₂]
    exact ⟨dvd_add hd dvd_rfl, add_nonneg hn ht.le, fun _ ↦ add_pos_of_nonneg_of_pos hn ht⟩

/-- At a zero of a parameter, the order of every rational function of the
parameter is a multiple of its order. -/
theorem ord_dvd_of_mem {t x : M} (ht : 0 < w.ord t) (hx : x ∈ k⟮t⟯) :
    w.ord t ∣ w.ord x := by
  obtain ⟨p, q, he⟩ := (mem_adjoin_simple_iff k _).mp hx
  rw [he, div_eq_mul_inv]
  by_cases hp : aeval t p = 0
  · rw [hp, zero_mul, w.ord_zero]; exact dvd_zero _
  by_cases hq : aeval t q = 0
  · rw [hq, inv_zero, mul_zero, w.ord_zero]; exact dvd_zero _
  rw [w.ord_mul hp (inv_ne_zero hq), w.ord_inv]
  exact dvd_add (ord_polynomial w ht p hp).1 (dvd_neg.mpr (ord_polynomial w ht q hq).1)

variable [Algebra k F] [Algebra F M] [IsScalarTower k F M]

/-- Orders of elements of a rational subfield at a specialization. -/
theorem ord_dvd {s : F} (hs : k⟮s⟯ = ⊤) {a : k}
    (ht : 0 < w.ord (algebraMap F M (s - algebraMap k F a))) (x : F) :
    w.ord (algebraMap F M (s - algebraMap k F a)) ∣ w.ord (algebraMap F M x) := by
  apply ord_dvd_of_mem w ht
  let f := IsScalarTower.toAlgHom k F M
  let E := k⟮algebraMap F M (s - algebraMap k F a)⟯
  have hi : k⟮s⟯ ≤ E.comap f := by
    apply adjoin_simple_le_iff.mpr
    change algebraMap F M s ∈ E
    have he : algebraMap F M (s - algebraMap k F a) ∈ E := mem_adjoin_simple_self _ _
    rw [map_sub, ← IsScalarTower.algebraMap_apply] at he
    exact sub_add_cancel (algebraMap F M s) (algebraMap k M a) ▸
      E.add_mem he (E.algebraMap_mem a)
  rw [hs] at hi
  exact hi (show x ∈ (⊤ : IntermediateField k F) from mem_top)

end Nyll.NeukirchUchida.Gonality
