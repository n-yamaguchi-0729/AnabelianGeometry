/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.AffineGeometricTangentFiniteEtale
public import Nyll.SchemeTheory.RingTheory.GenericFiber.FiniteFibreMaximal

/-! # Tangent spaces and the coordinate algebra of a fibre -/

@[expose] public section

namespace Algebra.FiniteFibre

variable {K A B C : Type*} [Field K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra K A] [Algebra K B] [Algebra K C] {q : A →ₐ[K] K}
  (π : B →ₐ[K] C)

/-- Restriction of a point of the quotient algebra to the original ring. -/
def restrictPoint (hπ : ∀ a, π (algebraMap A B a) = algebraMap K C (q a))
    {D : Type*} [CommRing D] [Algebra K D] (u : C →ₐ[K] D) : Points B q D := by
  refine ⟨u.comp π, fun a => ?_⟩
  rw [AlgHom.comp_apply, hπ, AlgHom.commutes]

theorem restrictPoint_injective (hs : Function.Surjective π)
    (hπ : ∀ a, π (algebraMap A B a) = algebraMap K C (q a))
    {D : Type*} [CommRing D] [Algebra K D] :
    Function.Injective (restrictPoint π hπ (D := D)) := by
  intro f g h
  apply AlgHom.ext
  intro c
  obtain ⟨b, rfl⟩ := hs c
  exact DFunLike.congr_fun (congrArg Subtype.val h) b

/-- A finite type quotient with zero relative tangent spaces is finite étale over K. -/
theorem etale_of_subsingleton [IsAlgClosed K] [Algebra.FiniteType K C]
    (hs : Function.Surjective π) (hπ : ∀ a, π (algebraMap A B a) = algebraMap K C (q a))
    (ht : ∀ x : Points B q K, Subsingleton (Lifts x)) :
    Module.Finite K C ∧ Algebra.Etale K C := by
  refine Algebra.finite_etale_of_subsingleton_geometricPointLifts (L := K) fun x => ?_
  let lift : {f : C →ₐ[K] DualNumber K // (TrivSqZeroExt.fstHom K K K).comp f = x} →
      Lifts (restrictPoint π hπ x) := fun f =>
    ⟨restrictPoint π hπ f.val, AlgHom.ext fun b => DFunLike.congr_fun f.property (π b)⟩
  constructor
  intro f g
  have he := (ht (restrictPoint π hπ x)).elim (lift f) (lift g)
  exact Subtype.ext (restrictPoint_injective π hs hπ (congrArg Subtype.val he))

end Algebra.FiniteFibre
