/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup

/-!
Torsion divisor classes admit rational functions with orders divisible by the torsion exponent.
-/

@[expose] public section

section ProofImplementation

namespace JacobianVarieties.Pic0.Proofs.Pic0_exists_mk_eq_and_dvd_ord_of_mem_torsion

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Pic0.exists_mk_eq_and_dvd_ord_of_mem_torsion
    {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ} {x : Pic0 K F}
    (hx : x ∈ Pic0.torsion K F n) :
    ∃ (D : Divisor.degZero (K := K) (F := F)) (f : F),
      Pic0.mk D = x ∧ f ≠ 0 ∧ (∀ v : Place K F, (n : ℤ) ∣ v.ord f) ∧
        ∀ v : Place K F, v.ord f = n * (D : Divisor K F) v := by
  obtain ⟨D, hD⟩ := Pic0.mk_surjective x
  let H := (Divisor.principal (K := K) (F := F)).addSubgroupOf
    (Divisor.degZero (K := K) (F := F))
  have killed : (QuotientAddGroup.mk' H) ((n : ℤ) • D) = 0 := by
    rw [map_zsmul]
    change (n : ℤ) • Pic0.mk D = 0
    rw [hD]
    exact Pic0.mem_torsion.mp hx
  have mem : (n : ℤ) • D ∈ H := (QuotientAddGroup.eq_zero_iff ((n : ℤ) • D)).mp killed
  have principal : Divisor.IsPrincipal ((n : ℤ) • (D : Divisor K F)) := by
    unfold H at mem
    rw [AddSubgroup.mem_addSubgroupOf, AddSubgroupClass.coe_zsmul] at mem
    exact Divisor.mem_principal.mp mem
  obtain ⟨f, hf, h⟩ := principal
  simp only [smul_apply, smul_eq_mul] at h
  exact ⟨D, f, hD, hf, fun v => ⟨_, (h v).symm⟩, fun v => (h v).symm⟩

end JacobianVarieties.Pic0.Proofs.Pic0_exists_mk_eq_and_dvd_ord_of_mem_torsion
end ProofImplementation
