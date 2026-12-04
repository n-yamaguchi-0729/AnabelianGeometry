/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.FiniteEtaleCoverCriterion
public import Mathlib.NumberTheory.RamificationInertia.Ramification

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
      p.Coprime ((IsLocalRing.maximalIdeal A).ramificationIdx' q) := by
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
  let qB : Ideal B.carrier := q.map eB
  have hqB : qB.IsMaximal := Ideal.map_isMaximal_of_equiv eB
  have : IsDedekindDomain B.carrier :=
    nativeFieldNormalization_isDedekindDomain A U.functionField C.carrier
  have : Module.IsTorsionFree A B.carrier :=
    nativeFieldNormalization_isTorsionFree A U.functionField C.carrier
  let S := finiteLevelNormalizationSubalgebra A U.functionField Ω E
  let D := (normalizationCommAlgCat A Ω).carrier
  let f : B.carrier →ₐ[A] D := subalgebraNormalizationMap S
  let _ : Algebra B.carrier D := f.toRingHom.toAlgebra
  have : IsScalarTower A B.carrier D :=
    IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  have : Algebra.IsIntegral A D :=
    inferInstanceAs (Algebra.IsIntegral A (integralClosure A Ω))
  have : Algebra.IsIntegral B.carrier D := Algebra.IsIntegral.tower_top A
  obtain ⟨Q, hQ, hcontract⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := D) qB (by
      change RingHom.ker f.toRingHom ≤ qB
      rw [(RingHom.injective_iff_ker_eq_bot f.toRingHom).mp
        (subalgebraNormalizationRingMap_injective S)]
      exact bot_le)
  have : Q.IsMaximal := hQ
  have hprime : finiteAbsoluteNormalizationPrime A U.functionField Ω Q E = qB := hcontract
  have hlying :
      (finiteAbsoluteNormalizationPrime A U.functionField Ω Q E).LiesOver
        (IsLocalRing.maximalIdeal A) :=
    subalgebraNormalizationPrime_liesOver_maximalIdeal S Q
  have : qB.LiesOver (IsLocalRing.maximalIdeal A) := hprime ▸ hlying
  have hcop := ((finiteGaloisCover_wild_fixed_iff A Ω W w Q p).mp (hfixed Q)).1
  change p.Coprime
    ((finiteAbsoluteNormalizationPrime A U.functionField Ω Q E).ramificationIdx A) at hcop
  rw [hprime] at hcop
  have hidx : (IsLocalRing.maximalIdeal A).ramificationIdx' qB = qB.ramificationIdx A :=
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ (IsDiscreteValuationRing.not_a_field A)
  rw [← hidx, show qB = q.map eB from rfl,
    Ideal.ramificationIdx'_map_eq] at hcop
  exact hcop

end EtaleFundamentalGroups.Inertia
