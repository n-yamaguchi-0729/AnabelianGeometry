/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.FiniteFamily
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Properties

/-! # Divisor families on a curve over a field -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Morphisms

universe u

namespace AlgebraicCurve

variable {k : Type u} [Field k]

/-- Field-valued presentation of the finite Hilbert functor. -/
structure RelEffDivisor (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of k)) (r : ℕ)
    (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of k)) where
  /-- Equations for the family. -/
  I : (pullback c t).IdealSheafData
  /-- Finiteness over the parameter scheme. -/
  isFinite : IsFinite (I.subschemeι ≫ pullback.snd c t)
  /-- Flatness over the parameter scheme. -/
  flat : Flat (I.subschemeι ≫ pullback.snd c t)
  /-- Constant fibre length. -/
  finrank_eq : ∀ s, (I.subschemeι ≫ pullback.snd c t).finrank s = r

variable {C T Csym : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of k)}
    {t : T ⟶ Spec (CommRingCat.of k)} {csym : Csym ⟶ Spec (CommRingCat.of k)} {r : ℕ}

/-- The rank criterion recovers finite presentation, without hypotheses on the test scheme. -/
noncomputable def RelEffDivisor.relativeEquiv (c : C ⟶ Spec (CommRingCat.of k)) (r : ℕ)
    (t : T ⟶ Spec (CommRingCat.of k)) :
    RelEffDivisor C c r T t ≃ RelEffCartierDiv c r t where
  toFun D := by
    have := D.isFinite
    have := D.flat
    exact RelEffCartierDiv.ofFiniteLocallyFreeOfRank c t D.I r
      ((isFiniteLocallyFreeOfRank_iff_forall_finrank_eq _ r).mpr D.finrank_eq)
  invFun D := ⟨D.I, D.isFinite, D.flat, D.finrank_eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

open RelEffDivisor

@[ext] lemma RelEffDivisor.ext {D₁ D₂ : RelEffDivisor C c r T t} (h : D₁.I = D₂.I) : D₁ = D₂ :=
  (relativeEquiv c r t).injective (RelEffCartierDiv.ext h)

variable (Dcan : RelEffDivisor C c r Csym csym) (φ : T ⟶ Csym) (hφ : φ ≫ csym = t)

/-- Change parameters using the relative Hilbert family. -/
noncomputable def RelEffDivisor.pullbackAlong : RelEffDivisor C c r T t :=
  (relativeEquiv c r t).symm ((relativeEquiv c r csym Dcan).pullbackAlong φ hφ)

/-- The fibre product relation on divisor families. -/
def PullsBack (D' : RelEffDivisor C c r T t) : Prop :=
  PullsBackOver (relativeEquiv c r csym Dcan) φ hφ (relativeEquiv c r t D')

theorem pullsBack_pullbackAlong : PullsBack Dcan φ hφ (Dcan.pullbackAlong φ hφ) :=
  pullsBackOver_pullbackAlong (relativeEquiv c r csym Dcan) φ hφ

lemma RelEffDivisor.pullbackAlong_comp {T' : Scheme.{u}} {t' : T' ⟶ Spec (CommRingCat.of k)}
    (φ' : T' ⟶ T) (hφ' : φ' ≫ t = t') :
    (Dcan.pullbackAlong φ hφ).pullbackAlong φ' hφ' =
      Dcan.pullbackAlong (φ' ≫ φ) (by rw [Category.assoc, hφ, hφ']) :=
  congrArg (relativeEquiv c r t').symm
    ((relativeEquiv c r csym Dcan).pullbackAlong_comp φ hφ φ' hφ')

variable {Dcan φ hφ} {D' : RelEffDivisor C c r T t} (h : PullsBack Dcan φ hφ D')

include h in
lemma PullsBack.eq_pullbackAlong : D' = Dcan.pullbackAlong φ hφ :=
  (relativeEquiv c r t).injective
    (PullsBackOver.eq_pullbackAlong (D := relativeEquiv c r csym Dcan)
      (D' := relativeEquiv c r t D') (φ := φ) (hφ := hφ) h)

include h in
lemma PullsBack.isPullback :
    ∃ ψ : D'.I.subscheme ⟶ Dcan.I.subscheme,
      IsPullback ψ (D'.I.subschemeι ≫ pullback.snd c t)
        (Dcan.I.subschemeι ≫ pullback.snd c csym) φ :=
  PullsBackOver.isPullback (D := relativeEquiv c r csym Dcan)
    (D' := relativeEquiv c r t D') (φ := φ) (hφ := hφ) h

/-- A family classifying integral test schemes, with uniqueness on reduced test schemes. -/
structure UnivDivisorPack (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of k)) (r : ℕ)
    (Csym : Scheme.{u}) (csym : Csym ⟶ Spec (CommRingCat.of k)) where
  /-- The universal point of the divisor functor. -/
  Dcan : RelEffDivisor C c r Csym csym
  /-- Surjectivity of evaluation on integral schemes of finite type. -/
  exists_pullsBack (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of k)) [IsIntegral T]
      [LocallyOfFiniteType t] [QuasiCompact t] (D' : RelEffDivisor C c r T t) :
      ∃ (φ : T ⟶ Csym) (hφ : φ ≫ csym = t), PullsBack Dcan φ hφ D'
  /-- Injectivity of evaluation on reduced schemes of finite type. -/
  eq_of_pullsBack (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of k)) [IsReduced T]
      [LocallyOfFiniteType t] [QuasiCompact t] (D' : RelEffDivisor C c r T t)
      (φ₁ φ₂ : T ⟶ Csym) (hφ₁ : φ₁ ≫ csym = t) (hφ₂ : φ₂ ≫ csym = t) :
      PullsBack Dcan φ₁ hφ₁ D' → PullsBack Dcan φ₂ hφ₂ D' → φ₁ = φ₂

end AlgebraicCurve
