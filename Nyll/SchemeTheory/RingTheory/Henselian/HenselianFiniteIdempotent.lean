/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Henselian.HenselianFactorization
public import Nyll.SchemeTheory.RingTheory.Idempotents.IdempotentAnnihilator
public import Nyll.SchemeTheory.RingTheory.Idempotents.IdempotentFromCoprimeFactors
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Ring
import StacksFrontier.RingTheory.Henselian.Pair.Operations

/-!
# Lifting arbitrary quotient idempotents in finite algebras

A finite algebra inherits the Henselian pair along the extended ideal by
Stacks Tag 09XK. For that pair, the idempotent criterion in Stacks Tag 09XI
supplies the lift.
-/

@[expose] public section

universe u v

namespace Algebra

/-- Every quotient idempotent of a finite algebra over a Henselian pair lifts
to an idempotent of the original algebra. -/
theorem exists_idempotent_lift_of_finite
    {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] (I : Ideal R) [HenselianRing R I] (b : B)
    (hb : IsIdempotentElem (Ideal.Quotient.mk (I.map (algebraMap R B)) b)) :
    ∃ e : B, IsIdempotentElem e ∧
      Ideal.Quotient.mk (I.map (algebraMap R B)) e =
        Ideal.Quotient.mk (I.map (algebraMap R B)) b := by
  let J := I.map (algebraMap R B)
  have hJ : HenselianPair B J :=
    henselianPair_map_of_isIntegral I (henselianPair_of_henselianRing R I)
  have hbij : InducesBijectionOnIdempotents J := by
    have all := ((henselianPair_tfae_exists.{v, v} B J).out 1 3).mp hJ
    simpa only [Algebra.algebraMap_self, Ideal.map_id] using
      all B
  obtain ⟨e, he⟩ := hbij.2 ⟨Ideal.Quotient.mk J b, hb⟩
  exact ⟨e.val, e.property, congrArg Subtype.val he⟩

end Algebra
