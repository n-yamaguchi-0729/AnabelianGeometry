/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveMetabelianAbelianAction
public import Nyll.AnabelianGeometry.WeightFiltration.GeometricPrimaryFunctoriality
public import Nyll.ProCGroups.Abelian.MaximalProPAbelianization
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence

/-! # Cyclotomic recognition on the original metabelian curve -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open EtaleFundamentalGroups
open ProCGroups ProCGroups.Abelian ProCGroups.ProC
open ProCGroups.FiniteStepSolvableQuotients AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance recognitionAbelianTDS (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

section AbelianComparison

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k))
    [ConnectedSpace (pullback (specMap k κ) f : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ pullback (specMap k κ) f)
    (p : ℕ) [Fact p.Prime]

local notation "Δ" => π₁ᵉᵗ(y)
local notation "P" => Δ ⧸ proCResidualCore (FiniteGroupClass.pGroup p) Δ
local notation "G" => MaxSolvQuot P 2
local notation "q" => arithmeticFundamentalGroupHom k κ f (y ≫ pullback.snd (specMap k κ) f)
local notation "r" => arithmeticProPMetabelianProjection p q
local notation "galoisAut" => geometricPrimaryGaloisAut k κ f y p

/-- The abelianization of the original pro-p metabelian group is the
actual geometric primary abelianization, with the original representatives. -/
def metabelianPrimaryAbelianEquiv : AbelianProPQuotient p Δ ≃ₜ* TopologicalAbelianization G :=
  (maximalProPAbelianizationEquiv p (ContinuousMonoidHom.quotientMk _)
    (isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation p)
      (FiniteGroupClass.pGroup_hereditary p))).trans (metabelianAbelianizationEquiv P)

omit [IsSepClosure k κ] [CompactSpace X] [QuasiSeparatedSpace X]
  [ConnectedSpace (pullback (specMap k κ) f : Scheme)] [IsSepClosed Ω] in
theorem metabelianPrimaryAbelianEquiv_apply_mk (a : Δ) :
    metabelianPrimaryAbelianEquiv k κ f y p (AbelianProPQuotient.mk p Δ a) =
      TopologicalAbelianization.mk G (proPMetabelianMk p Δ a) := rfl

/-- Conjugation by an arithmetic lift induces the original Galois action
through the primary abelian comparison. -/
theorem metabelianPrimaryAbelianEquiv_action
    (h : ArithmeticProPMetabelianQuotient p q) (x : AbelianProPQuotient p Δ) :
    let E := metabelianPrimaryAbelianEquiv k κ f y p
    E (galoisAut (r h) x) =
      TopologicalAbelianization.congr (geometricProPMetabelianConjugation k κ X f y p h)
        (E x) := by
  intro E
  let π : Δ →ₜ* P := ContinuousMonoidHom.quotientMk _
  let qA := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p)
    (TopologicalAbelianization Δ))
  let C := geometricProPMetabelianConjugation k κ X f y p h
  obtain ⟨u, rfl⟩ := AbelianProPQuotient.surjective_mk p Δ x
  let m := proPMetabelianMk p Δ
  let F := metabelianAbelianizationEquiv P
  have he (b : TopologicalAbelianization Δ) :
      E (qA b) = F (TopologicalAbelianization.map π b) := by
    obtain ⟨a, rfl⟩ := TopologicalAbelianization.surjective_mk Δ b
    exact metabelianPrimaryAbelianEquiv_apply_mk k κ f y p a
  let b := geometricAbelianGaloisAction k κ X f y (r h) (TopologicalAbelianization.mk Δ u)
  have hg : metabelianAbelianProjection P (C (m u)) = TopologicalAbelianization.map π b :=
    geometricProPMetabelianConjugation_abelian_apply_mk k κ X f y p h u
  change E (qA b) = TopologicalAbelianization.congr C (E (AbelianProPQuotient.mk p Δ u))
  calc
    _ = F (TopologicalAbelianization.map π b) := he b
    _ = F (metabelianAbelianProjection P (C (m u))) := congrArg F hg.symm
    _ = TopologicalAbelianization.mk G (C (m u)) :=
      metabelianAbelianizationEquiv_projection P (C (m u))
    _ = _ := (TopologicalAbelianization.congr_apply_mk C (m u)).symm.trans
      (congrArg (TopologicalAbelianization.congr C)
        (metabelianPrimaryAbelianEquiv_apply_mk k κ f y p u).symm)

end AbelianComparison

end AnabelianGeometry.WeightFiltration
