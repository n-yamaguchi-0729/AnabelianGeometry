/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Basic
import StacksFrontier.RingTheory.Henselian.UnramifiedAlgHomExt
import StacksFrontier.RingTheory.Henselian.Pair.Lifting.Algebra

/-!
# Lifting pointed étale maps into a Henselian target

A map from an étale algebra into the quotient of a Henselian target lifts by
the smooth lifting theorem in Stacks Tag 0H74. Jacobson rigidity supplies
uniqueness.

This is the affine pointed-lifting supplier for maps from the constructed
geometric stalk into an actual strictly henselian local target.
-/

@[expose] public section

noncomputable section

namespace Algebra.Etale

universe u v

/-- Reduction modulo a Henselian ideal in the target gives a bijection on
maps out of every étale A-algebra. The source and target rings share a universe,
and the base ring A may have an independent universe. -/
theorem bijective_comp_quotient_of_henselian_target
    {A : Type u} {B S : Type v}
    [CommRing A] [CommRing B] [CommRing S] [Algebra A B] [Algebra A S]
    [Algebra.Etale A B] (I : Ideal S) [HenselianRing S I] :
    Function.Bijective
      ((Ideal.Quotient.mkₐ A I).comp : (B →ₐ[A] S) → B →ₐ[A] S ⧸ I) := by
  refine ⟨?_, fun f =>
    exists_lift_of_smooth_of_henselianPair I (henselianPair_of_henselianRing S I) f⟩
  intro f g h
  exact Stacks.Henselian.FiniteEtaleEquivalence.algHom_ext_of_le_jacobson A
    (I := I) (by simpa only [Ideal.jacobson_bot] using HenselianRing.jac (R := S) (I := I))
    (AlgHom.congr_fun h)

end Algebra.Etale
