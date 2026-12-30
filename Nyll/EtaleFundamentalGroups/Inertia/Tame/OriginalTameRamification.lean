/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.FiniteEtaleCoverCriterion
public import Mathlib.NumberTheory.RamificationInertia.Ramification
import StacksFrontier.RingTheory.DiscreteValuationRing.EppRamificationTransport

/-!
# Tame ramification on the original cover function field

The actual wild action is tested on every absolute normalization prime. The resulting
prime-to-characteristic ramification statement concerns every maximal ideal of the original
cover's integral closure. The auxiliary embedding selected by a geometric fiber point is
removed by the induced integral-closure algebra equivalence.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Inertia

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory SchemeTheory

universe u v

private theorem exists_maximal_over_equiv
    {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra A D] [Algebra.IsIntegral A D]
    (e : B ≃ₐ[A] C) (f : C →ₐ[A] D) (hf : Function.Injective f)
    (q : Ideal B) [q.IsMaximal] :
    ∃ Q : Ideal D, Q.IsMaximal ∧
      q.ramificationIdx A = (Q.comap f.toRingHom).ramificationIdx A := by
  let _ : Algebra C D := f.toRingHom.toAlgebra
  have : IsScalarTower A C D := IsScalarTower.of_algHom f
  have : Algebra.IsIntegral C D := Algebra.IsIntegral.tower_top A
  have : FaithfulSMul C D := (faithfulSMul_iff_algebraMap_injective C D).mpr hf
  let P := q.map e.toRingEquiv.toRingHom
  have : P.IsMaximal := Ideal.map_isMaximal_of_equiv (p := q) e.toRingEquiv
  obtain ⟨Q, hQ, h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := D) P
  refine ⟨Q, hQ, ?_⟩
  have hq : Q.comap f.toRingHom = P := h.over.symm
  rw [hq]
  exact Stacks.DiscreteValuationRing.EppLevelInduction.ramificationIdx_map
    (RingEquiv.refl A) e.toRingEquiv (fun a ↦ (e.commutes a).symm) q

/-- Trivial actual wild action implies prime-to-characteristic ramification
at every maximal prime of the literal original cover normalization. -/
theorem finiteGaloisCover_original_ramification_coprime_of_wild_fixed
    {U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    (A : Type v) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra A U.functionField] [IsFractionRing A U.functionField]
    (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
    [Algebra A Ω] [IsScalarTower A U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (W : FiniteEtale U) [IsGalois W]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField A) p]
    (hfixed : ∀ (Q : Ideal (normalizationCommAlgCat A Ω).carrier) [Q.IsMaximal],
      ∀ σ : (actualNormalizationWildGroup A U.functionField Ω Q).carrier,
        ∀ a : (fiber (U.genericExtensionMorphism Ω)).obj W,
          (fieldSourceAbsoluteGaloisHom U.functionField Ω
            (U.fromSpecStalk (genericPoint U)) σ.val.val).asIso.hom.app W a = a) :
    let _ : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let _ : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let _ : Algebra A W.left.functionField :=
      ((algebraMap U.functionField W.left.functionField).comp
        (algebraMap A U.functionField)).toAlgebra
    let _ : IsScalarTower A U.functionField W.left.functionField :=
      IsScalarTower.of_algebraMap_eq' rfl
    ∀ (q : Ideal (integralClosure A W.left.functionField)) [q.IsMaximal],
      p.Coprime (q.ramificationIdx A) := by
  intro hIntegral alg algA hTower q hq
  let w : (fiber (U.genericExtensionMorphism Ω)).obj W := Classical.choice inferInstance
  let E := pointedFiniteGaloisCoverField Ω W w
  let C := finiteLevelFieldAlgebra A U.functionField Ω E
  have : IsScalarTower A U.functionField C.carrier :=
    finiteLevelFieldAlgebra_tower A U.functionField Ω E
  let B := finiteAbsoluteNormalizationAlgebra A U.functionField Ω E
  let i := finiteEtaleFiberPointFunctionFieldAlgHom W w
  let e : W.left.functionField ≃ₐ[U.functionField] C.carrier := i.equivFieldRange
  let eB : integralClosure A W.left.functionField ≃ₐ[A] B.carrier :=
    (e.restrictScalars A).mapIntegralClosure
  let S := finiteLevelNormalizationSubalgebra A U.functionField Ω E
  let D := (normalizationCommAlgCat A Ω).carrier
  let f : B.carrier →ₐ[A] D := subalgebraNormalizationMap S
  have : Algebra.IsIntegral A D :=
    inferInstanceAs (Algebra.IsIntegral A (integralClosure A Ω))
  obtain ⟨Q, hQ, hidx⟩ :=
    exists_maximal_over_equiv eB f (subalgebraNormalizationRingMap_injective S) q
  have : Q.IsMaximal := hQ
  rw [hidx]
  exact ((finiteGaloisCover_wild_fixed_iff A Ω W w Q p).mp (hfixed Q)).1

end EtaleFundamentalGroups.Inertia
