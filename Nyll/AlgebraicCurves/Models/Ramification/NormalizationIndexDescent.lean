/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.OriginalTameRamification
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Tame normalization indices descend through finite field towers

Every original lower normalization prime lifts to an upper one. The actual ideal-index tower
formula makes the lower index divide the upper index. This removes a Galois hypothesis by
applying a proved tame Galois domination while retaining the original lower field and
normalization.
-/

@[expose] public section

noncomputable section

namespace SchemeTheory

open EtaleFundamentalGroups.Inertia

/-- Prime-to-`p` ramification of the upper original finite normalization
implies the same for the original lower normalization, with no Galois hypothesis. -/
theorem coprime_normalization_ramification_descends
    (A K L E : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field L] [Field E]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    [Algebra A L] [Algebra A E] [IsScalarTower A K L] [IsScalarTower A K E]
    [IsScalarTower A L E]
    [FiniteDimensional K L] [FiniteDimensional K E]
    [Algebra.IsSeparable K L] [Algebra.IsSeparable K E]
    (p : ℕ)
    (htame : ∀ (Q : Ideal (integralClosure A E)) [Q.IsMaximal],
      p.Coprime (Q.ramificationIdx A))
    (q : Ideal (integralClosure A L)) [q.IsMaximal] :
    p.Coprime (q.ramificationIdx A) := by
  let B := integralClosure A L
  let C := integralClosure A E
  have : IsDedekindDomain B := integralClosure.isDedekindDomain A K L
  let f : B →ₐ[A] C := (IsScalarTower.toAlgHom A L E).mapIntegralClosure
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply (algebraMap L E).injective
    exact congrArg (fun z : C => (z : E)) hxy
  let : Algebra B C := f.toRingHom.toAlgebra
  have : Module.IsTorsionFree B C := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  have : IsScalarTower A B C := IsScalarTower.of_algHom f
  have : Algebra.IsIntegral B C := Algebra.IsIntegral.tower_top A
  obtain ⟨Q, hQ, hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (R := B) (S := C) q
  have : Q.IsMaximal := hQ
  have : Q.LiesOver q := hOver
  exact (htame Q).of_dvd_right (Ideal.ramificationIdx_below_dvd (R := A) q Q)

end SchemeTheory
