/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.GeometricOuterOfSchemeIso
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection

/-! # Tame and étale geometric outer isomorphisms in characteristic zero -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Tame ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

variable (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
  [IsAlgClosure k K] [IsSepClosure k K]
  {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)

/-- The actual restriction from étale to tame covers preserves the original arithmetic marking. -/
def etaleToTameOverEquivOfCharZero :
    OverQuotientEquiv (arithmeticFundamentalGroupHom k K (j ≫ c) x).toMonoidHom
      (tameArithmeticProjection k K c j x).toMonoidHom :=
  ⟨tameProjectionEquivOfCharZero c j x, tameArithmeticProjection_apply_projection k K c j x⟩

section TwoCurves

variable {D Y : Scheme.{u}} [IsIntegral D] [IsIntegral Y]
  (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]
  (i : Y ⟶ D) [IsOpenImmersion i]
  {Λ : Type u} [Field Λ] [IsSepClosed Λ] (y : Spec (.of Λ) ⟶ Y)

local notation "p" => arithmeticFundamentalGroupHom k K (j ≫ c) x
local notation "q" => arithmeticFundamentalGroupHom k K (i ≫ d) y
local notation "pT" => tameArithmeticProjection k K c j x
local notation "qT" => tameArithmeticProjection k K d i y

/-- Transport between isomorphisms across marked changes of the source and target groups. -/
def OuterEquiv.transport {G G' H H' Γ : Type*}
    [Group G] [Group G'] [Group H] [Group H'] [Group Γ]
    [TopologicalSpace G] [TopologicalSpace G'] [TopologicalSpace H] [TopologicalSpace H']
    {p₀ : G →* Γ} {p₁ : G' →* Γ} {q₀ : H →* Γ} {q₁ : H' →* Γ}
    (a : OuterEquiv p₀ p₁) (b : OuterEquiv q₀ q₁) : OuterEquiv p₀ q₀ ≃ OuterEquiv p₁ q₁ where
  toFun e := a.symm.trans (e.trans b)
  invFun e := a.trans (e.trans b.symm)
  left_inv e := by
    change a.trans ((a.symm.trans (e.trans b)).trans b.symm) = e
    rw [OuterEquiv.trans_assoc a.symm]
    rw [← OuterEquiv.trans_assoc a, OuterEquiv.self_trans_symm, OuterEquiv.refl_trans,
      OuterEquiv.trans_assoc, OuterEquiv.self_trans_symm, OuterEquiv.trans_refl]
  right_inv e := by
    change a.symm.trans ((a.trans (e.trans b.symm)).trans b) = e
    rw [OuterEquiv.trans_assoc a]
    rw [← OuterEquiv.trans_assoc a.symm, OuterEquiv.symm_trans_self, OuterEquiv.refl_trans,
      OuterEquiv.trans_assoc, OuterEquiv.symm_trans_self, OuterEquiv.trans_refl]

/-- Étale and tame arithmetic geometric outer isomorphisms agree in characteristic zero. -/
def etaleTameGeometricOuterEquivOfCharZero :
    OuterEquiv (p).toMonoidHom (q).toMonoidHom ≃ OuterEquiv (pT).toMonoidHom (qT).toMonoidHom :=
  OuterEquiv.transport (OuterEquiv.mk (etaleToTameOverEquivOfCharZero k K c j x))
    (OuterEquiv.mk (etaleToTameOverEquivOfCharZero k K d i y))

/-- The same comparison identifies the original arithmetic three-step outer isomorphism spaces. -/
def etaleTameThreeStepOuterEquivOfCharZero :
    OuterEquiv (arithmeticThreeStepProjection p).toMonoidHom
      (arithmeticThreeStepProjection q).toMonoidHom ≃
    OuterEquiv (arithmeticThreeStepProjection pT).toMonoidHom
      (arithmeticThreeStepProjection qT).toMonoidHom :=
  OuterEquiv.transport
    (OuterEquiv.mk ((etaleToTameOverEquivOfCharZero k K c j x).threeStep p pT))
    (OuterEquiv.mk ((etaleToTameOverEquivOfCharZero k K d i y).threeStep q qT))

end TwoCurves

end AnabelianGeometry.ArithmeticIsomorphisms
