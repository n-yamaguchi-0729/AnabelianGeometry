/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.PointedPicard
public import Nyll.JacobianVarieties.Generalized.ModulusClassAbel

/-! # Descent of a generalized Abel correspondence to the ordinary Picard group -/

public section

namespace AlgebraicCurve.Modulus

variable {K F L α : Type*} [Field K] [Field F] [Algebra K F] [HasPrincipalDivisors K F]
  (m : Modulus K F)

/-- Forgetting a modulus sends the pointed generalized Abel class to
the usual point-minus-degree-times-base-point divisor class. -/
theorem toPic0_classAbel_of_away (p : Place K F) (hp : m p = 0) (hdeg : p.deg = 1)
    (v : Place K F) (hv : m v = 0) :
    m.toPic0 (m.classAbel p hp hdeg v) = Pic0.placeDifference p hdeg v := by
  rw [m.classAbel_of_away p hp hdeg v hv, toPic0_mkZero, Pic0.placeDifference,
    Pic0.pointedClass_mk]
  apply congrArg Pic0.mk
  apply Subtype.ext
  change Finsupp.single v (1 : ℤ) -
    Divisor.degree (Finsupp.single v 1) • Finsupp.single p 1 =
      Finsupp.single v 1 - Finsupp.single p (Divisor.degree (Finsupp.single v 1))
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

variable [Field L] [Algebra K L] [HasPrincipalDivisors K L]
  (n : Modulus K L) (θ : m.ClassGroupZero ≃+ n.ClassGroupZero)
  (hker : ∀ z, n.toPic0 (θ z) = 0 ↔ m.toPic0 z = 0)

include hker

/-- For arbitrary moduli the ordinary Picard quotient is recovered by
identifying its kernel. Both projections are surjective by moving divisors. -/
theorem existsUnique_pic0Equiv_of_ker :
    ∃! φ : Pic0 K F ≃+ Pic0 K L, ∀ z, φ (m.toPic0 z) = n.toPic0 (θ z) := by
  let t := n.toPic0.comp θ.toAddMonoidHom
  have hle : m.toPic0.ker ≤ t.ker := fun z hz => (hker z).mpr hz
  have hs := m.toPic0_surjective
  let f := m.toPic0.liftOfSurjective hs ⟨t, hle⟩
  have hf (z : m.ClassGroupZero) : f (m.toPic0 z) = n.toPic0 (θ z) :=
    m.toPic0.liftOfRightInverse_comp_apply
      (Function.surjInv hs) (Function.rightInverse_surjInv hs) ⟨t, hle⟩ z
  have hbij : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero f).mpr
      intro c hc
      obtain ⟨z, rfl⟩ := hs c
      exact (hker z).mp ((hf z).symm.trans hc)
    · intro c
      obtain ⟨z, rfl⟩ := n.toPic0_surjective c
      refine ⟨m.toPic0 (θ.symm z), ?_⟩
      rw [hf, θ.apply_symm_apply]
  let φ := AddEquiv.ofBijective f hbij
  refine ⟨φ, hf, ?_⟩
  intro ψ hψ
  apply AddEquiv.ext
  intro c
  obtain ⟨z, rfl⟩ := hs c
  exact (hψ z).trans (hf z).symm

/-- The same quotient isomorphism matches every specified open place.
Neither the modulus nor the open set has to be rationally split. -/
theorem exists_pic0Equiv_placeDifference_of_ker
    (p : Place K F) (hp : m p = 0) (hd : p.deg = 1)
    (q : Place K L) (hq : n q = 0) (hd' : q.deg = 1)
    (x : α → Place K F) (y : α → Place K L)
    (hx : ∀ i, m (x i) = 0) (hy : ∀ i, n (y i) = 0)
    (hθ : ∀ i, θ (m.classAbel p hp hd (x i)) = n.classAbel q hq hd' (y i)) :
    ∃ φ : Pic0 K F ≃+ Pic0 K L, (∀ z, φ (m.toPic0 z) = n.toPic0 (θ z)) ∧
      ∀ i, φ (Pic0.placeDifference p hd (x i)) = Pic0.placeDifference q hd' (y i) := by
  obtain ⟨φ, hf, -⟩ := m.existsUnique_pic0Equiv_of_ker n θ hker
  refine ⟨φ, hf, fun i => ?_⟩
  rw [← m.toPic0_classAbel_of_away p hp hd _ (hx i), hf, hθ,
    n.toPic0_classAbel_of_away q hq hd' _ (hy i)]

end AlgebraicCurve.Modulus
