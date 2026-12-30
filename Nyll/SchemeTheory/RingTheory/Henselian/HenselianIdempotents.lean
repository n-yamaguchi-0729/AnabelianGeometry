/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Henselian.HenselianFiniteIdempotent
public import Nyll.SchemeTheory.RingTheory.Idempotents.IntegralLocalizationIdempotentModel
public import Nyll.SchemeTheory.RingTheory.Idempotents.JacobsonIdempotentRigidity
public import Nyll.SchemeTheory.RingTheory.IntegralClosure.JacobsonIntegral
public import Nyll.SchemeTheory.RingTheory.QuotientBaseChange
import StacksFrontier.RingTheory.Henselian.Pair.Operations

/-!
# Idempotents in integral algebras over Henselian pairs

Stacks Tag 09XK extends the Henselian ideal to an integral algebra. The
idempotent criterion in Stacks Tag 09XI gives existence and uniqueness of
lifts along that quotient map.
-/

@[expose] public section

universe u v

namespace Algebra

/-- Reduction gives a bijection on idempotents of every integral algebra over
a Henselian pair. This includes all finite algebras and does not require
locality, completeness, or finite presentation. -/
theorem bijective_idempotents_quotient_of_henselian
    {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.IsIntegral R B] (I : Ideal R) [HenselianRing R I] :
    Function.Bijective (fun e : {e : B // IsIdempotentElem e} ↦
      (⟨Ideal.Quotient.mk (I.map (algebraMap R B)) e.val,
        e.property.map (Ideal.Quotient.mk (I.map (algebraMap R B)))⟩ :
          {e : B ⧸ I.map (algebraMap R B) // IsIdempotentElem e})) := by
  let J := I.map (algebraMap R B)
  have hJ : HenselianPair B J :=
    henselianPair_map_of_isIntegral I (henselianPair_of_henselianRing R I)
  have h : ∀ (T : Type v) [CommRing T] [Algebra B T] [Algebra.IsIntegral B T],
      InducesBijectionOnIdempotents (J.map (algebraMap B T)) :=
    ((henselianPair_tfae_exists.{v, v} B J).out 1 4).mp hJ
  change InducesBijectionOnIdempotents J
  simpa only [Algebra.algebraMap_self, Ideal.map_id] using h B

/-- Every quotient idempotent of an integral algebra over a Henselian pair
lifts, without a finite-type hypothesis on the algebra or any localization. -/
theorem exists_idempotent_lift_of_isIntegral
    {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.IsIntegral R B] (I : Ideal R) [HenselianRing R I] (b : B)
    (hb : IsIdempotentElem (Ideal.Quotient.mk (I.map (algebraMap R B)) b)) :
    ∃ e : B, IsIdempotentElem e ∧
      Ideal.Quotient.mk (I.map (algebraMap R B)) e =
        Ideal.Quotient.mk (I.map (algebraMap R B)) b := by
  obtain ⟨e, he⟩ := (bijective_idempotents_quotient_of_henselian (B := B) I).surjective
    ⟨Ideal.Quotient.mk (I.map (algebraMap R B)) b, hb⟩
  exact ⟨e.val, e.property, congrArg Subtype.val he⟩

end Algebra
