/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Tower
public import StacksFrontier.RingTheory.IntegralClosure.Pi
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Basic

/-!
# Integral closure in a finite product

The Stacks comparison `integralClosurePiEquiv` identifies the integral closure
of a finite product with the product of the integral closures. Apply it to the
maximal-ideal decomposition of a reduced Artinian algebra.
-/

@[expose] public section

noncomputable section

namespace SchemeTheory

universe u v

/-- The normalization of a reduced Artinian algebra is the product of the
normalizations in its actual maximal-ideal quotients. The algebra structures
are the canonical quotient and coordinatewise structures, with scalars
restricted from the Artinian algebra to the original base ring. -/
def integralClosureFactorsEquiv
    (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
    [IsArtinianRing A] [IsReduced A] :
    integralClosure R A ≃ₐ[R]
      ∀ m : MaximalSpectrum A, integralClosure R (A ⧸ m.asIdeal) :=
  (((IsArtinianRing.equivPi A).restrictScalars R).mapIntegralClosure).trans
    (integralClosurePiEquiv R (fun m : MaximalSpectrum A => A ⧸ m.asIdeal))

end SchemeTheory

end
