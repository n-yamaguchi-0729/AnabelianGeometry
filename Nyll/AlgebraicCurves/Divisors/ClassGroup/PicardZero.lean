/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup

/-!
# Pointed representatives of divisor classes
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve.Pic0

theorem mk_eq_zero_iff {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D : Divisor.degZero (K := K) (F := F)) :
    Pic0.mk D = 0 ↔ Divisor.IsPrincipal (D : Divisor K F) :=
  show QuotientAddGroup.mk D = (0 : Pic0 K F) ↔ D ∈ degreeRelations K F from
    QuotientAddGroup.eq_zero_iff D

theorem zsmul_mk {K F : Type*} [Field K] [Field F] [Algebra K F] (m : ℤ)
    (D : Divisor.degZero (K := K) (F := F)) : m • Pic0.mk D = Pic0.mk (m • D) :=
  (map_zsmul (QuotientAddGroup.mk' (degreeRelations K F)) m D).symm

theorem subsingleton_of_forall_isPrincipal (K F : Type*) [Field K] [Field F] [Algebra K F]
    (h : ∀ D : Divisor K F, Divisor.degree D = 0 → D.IsPrincipal) :
    Subsingleton (Pic0 K F) := by
  have vanishes (x : Pic0 K F) : x = 0 := by
    obtain ⟨D, rfl⟩ := mk_surjective x
    exact (mk_eq_zero_iff D).mpr (h D.val (Divisor.mem_degZero.mp D.property))
  exact ⟨fun x y => (vanishes x).trans (vanishes y).symm⟩

/-- Subtracting the degree at a fixed rational point splits the degree kernel. -/
def normalizeAt {K F : Type*} [Field K] [Field F] [Algebra K F]
    (b : Place K F) (hb : b.deg = 1) :
    Divisor K F →+ Divisor.degZero (K := K) (F := F) where
  toFun D := ⟨D - Divisor.degree D • Finsupp.single b (1 : ℤ), by
    rw [Divisor.mem_degZero, map_sub, map_zsmul, Divisor.degree_single, hb,
      Nat.cast_one, mul_one, smul_eq_mul, mul_one, sub_self]⟩
  map_zero' := Subtype.ext (by
    change (0 : Divisor K F) - Divisor.degree (0 : Divisor K F) • Finsupp.single b 1 = 0
    rw [map_zero, zero_smul, sub_zero])
  map_add' D E := Subtype.ext (by
    change D + E - Divisor.degree (D + E) • Finsupp.single b 1 =
      (D - Divisor.degree D • Finsupp.single b 1) + (E - Divisor.degree E • Finsupp.single b 1)
    rw [map_add, add_smul, sub_add_sub_comm])

theorem mem_closure_mk_single_sub_single
    {K F : Type*} [Field K] [Field F] [Algebra K F] (h1 : ∀ v : Place K F, v.deg = 1)
    (V₀ : Place K F) (x : Pic0 K F) :
    x ∈ AddSubgroup.closure
      {y : Pic0 K F | ∃ (V : Place K F)
        (h : Finsupp.single V (1 : ℤ) - Finsupp.single V₀ 1 ∈ Divisor.degZero (K := K) (F := F)),
        y = Pic0.mk ⟨Finsupp.single V (1 : ℤ) - Finsupp.single V₀ 1, h⟩} := by
  let p := normalizeAt V₀ (h1 V₀)
  let q : Divisor K F →+ Pic0 K F := (QuotientAddGroup.mk' (degreeRelations K F)).comp p
  suffices generated : ∀ A : Divisor K F, q A ∈ AddSubgroup.closure
      {y : Pic0 K F | ∃ (V : Place K F)
        (h : Finsupp.single V (1 : ℤ) - Finsupp.single V₀ 1 ∈ Divisor.degZero (K := K) (F := F)),
        y = Pic0.mk ⟨Finsupp.single V (1 : ℤ) - Finsupp.single V₀ 1, h⟩} by
    obtain ⟨D, rfl⟩ := mk_surjective x
    have fixed : p D.val = D := by
      apply Subtype.ext
      change D.val - Divisor.degree D.val • Finsupp.single V₀ 1 = D.val
      rw [Divisor.mem_degZero.mp D.property, zero_smul, sub_zero]
    have eq : q D.val = mk D := congrArg mk fixed
    rw [← eq]
    exact generated D.val
  intro A
  induction A using Finsupp.induction with
  | zero =>
    rw [map_zero]
    exact AddSubgroup.zero_mem _
  | single_add v n A _ _ ih =>
    rw [map_add, ← Finsupp.smul_single_one v n, map_zsmul]
    refine AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ ?_ n) ih
    have hd : Finsupp.single v (1 : ℤ) - Finsupp.single V₀ 1 ∈
        Divisor.degZero (K := K) (F := F) := by
      rw [Divisor.mem_degZero, map_sub, Divisor.degree_single, Divisor.degree_single,
        h1 v, h1 V₀, sub_self]
    refine AddSubgroup.subset_closure ⟨v, hd, ?_⟩
    change mk (p (Finsupp.single v 1)) = mk _
    apply congrArg mk
    apply Subtype.ext
    change Finsupp.single v (1 : ℤ) -
      Divisor.degree (Finsupp.single v (1 : ℤ)) • Finsupp.single V₀ 1 =
      Finsupp.single v 1 - Finsupp.single V₀ 1
    rw [Divisor.degree_single, h1 v, Nat.cast_one, mul_one, one_smul]

end AlgebraicCurve.Pic0
