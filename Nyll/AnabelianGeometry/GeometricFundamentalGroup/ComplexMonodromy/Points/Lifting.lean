/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Lifting points along integral extensions

A point with algebraically closed residue field lifts along an integral
extension. We allow the point to have nonzero kernel.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

variable {R B F : Type*} [CommRing R] [CommRing B] [IsDomain B] [Algebra R B]
  [Algebra.IsIntegral R B] [Field F] [IsAlgClosed F]

/-- Lift a ring map to an algebraically closed field along an integral
extension. The hypothesis on the kernel permits noninjective base maps. -/
theorem exists_ringHom_extension (f : R →+* F)
    (h : RingHom.ker (algebraMap R B) ≤ RingHom.ker f) :
    ∃ p : B →+* F, p.comp (algebraMap R B) = f := by
  have := RingHom.ker_isPrime f
  obtain ⟨Q, hQ, hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain _ h
  let g := Ideal.Quotient.lift (Q.under R) f (fun _ hx => hq.le hx)
  let : Algebra (R ⧸ Q.under R) F := g.toAlgebra
  have : Module.IsTorsionFree (R ⧸ Q.under R) F := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact fun hr => Ideal.Quotient.eq_zero_iff_mem.mpr (hq.ge hr)
  have : Module.IsTorsionFree (R ⧸ Q.under R) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr Ideal.algebraMap_quotient_injective
  let φ : (B ⧸ Q) →ₐ[R ⧸ Q.under R] F := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun r => ?_⟩
  exact φ.commutes (Ideal.Quotient.mk _ r)

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
