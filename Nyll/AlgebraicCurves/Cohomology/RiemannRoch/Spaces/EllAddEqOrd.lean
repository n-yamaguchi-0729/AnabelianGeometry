/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index

import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus

/-!
Dimensions of Riemann--Roch spaces under translation by the divisor of a nonzero function.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.Ell_add_of_forall_eq_ord

open AlgebraicCurve
open IndexOfSpecialty_eq_of_genusReached.AlgebraicCurve
  (lSpaceShiftEquiv)

universe u v

namespace RRSol

section principal

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem lSpace_add_map_mulLeft {D P : Divisor K F} {f : F} (hf : f ≠ 0)
    (hP : ∀ v : Place K F, P v = v.ord f) :
    (LSpace (D + P)).map (LinearMap.mulLeft K f) = LSpace D := by
  let e := (lSpaceShiftEquiv D hf hP).symm
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := (e ⟨x, hx⟩).property
    change x * f ∈ LSpace D at h
    simpa only [LinearMap.mulLeft_apply, mul_comm f x] using h
  · intro hy
    obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    refine ⟨x, x.property, ?_⟩
    change f * (x : F) = y
    rw [mul_comm f (x : F)]
    exact congrArg Subtype.val hx

theorem ell_add_of_forall_eq_ord {D P : Divisor K F} {f : F} (hf : f ≠ 0)
    (hP : ∀ v : Place K F, P v = v.ord f) : ell (D + P) = ell D :=
  (lSpaceShiftEquiv D hf hP).symm.finrank_eq

end principal

end RRSol

theorem _root_.AlgebraicCurve.ell_add_of_forall_eq_ord
    {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F] (D : Divisor K F) {P : Divisor K F}
    {f : F} (hf : f ≠ 0) (hP : ∀ v : Place K F, P v = v.ord f) :
    ell (D + P) = ell D :=
  RRSol.ell_add_of_forall_eq_ord hf hP
end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.Ell_add_of_forall_eq_ord
end ProofImplementation
