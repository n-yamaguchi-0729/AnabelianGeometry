/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.NoetherNormalization
import StacksFrontier.RingTheory.NoetherNormalization

/-! # Integral multiples in a generic Noether normalization -/

universe u v

/-- Clear denominators by powers of one base element. Only the base
must be a domain, since the finite model embeds as a subalgebra. -/
public theorem Algebra.exists_ne_zero_algebraicIndependent_forall_isIntegral_pow_smul_of_finiteType
    {R : Type u} {C : Type v} [CommRing R] [IsDomain R] [CommRing C]
    [Algebra R C] [FaithfulSMul R C] [Algebra.FiniteType R C] :
    ∃ r : R, r ≠ 0 ∧ ∃ (d : ℕ) (z : Fin d → C), AlgebraicIndependent R z ∧
      ∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin R (Set.range z)) (r ^ n • c) := by
  obtain ⟨d, B, y, r, hr, inj, fin, cover⟩ :=
    exists_subalgebra_finite_inj_aeval_pow_smul_mem R C
  let z : Fin d → C := B.val ∘ y
  let f : MvPolynomial (Fin d) R →ₐ[R] B := MvPolynomial.aeval y
  let g := B.val.comp f
  have eval : g = MvPolynomial.aeval z := by
    unfold g f
    rw [MvPolynomial.comp_aeval]
    rfl
  refine ⟨r, hr, d, z, ?_, fun c => ?_⟩
  · change Function.Injective (MvPolynomial.aeval z : MvPolynomial (Fin d) R →ₐ[R] C)
    rw [← eval]
    exact (show Function.Injective B.val from Subtype.val_injective).comp inj
  · obtain ⟨n, hn⟩ := cover c
    let b : B := ⟨r ^ n • c, hn⟩
    have integral : f.toRingHom.IsIntegral := RingHom.Finite.to_isIntegral fin
    have image : g.toRingHom.IsIntegralElem (r ^ n • c) :=
      (integral b).map B.val.toRingHom
    refine ⟨n, ?_⟩
    rw [Algebra.adjoin_range_eq_range_aeval, ← eval]
    exact RingHom.IsIntegralElem.of_comp (f := g.rangeRestrict.toRingHom)
      (g := algebraMap g.range C) image
