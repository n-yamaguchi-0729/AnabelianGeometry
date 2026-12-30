/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperAbelJacobiPrimaryQuotient
public import Nyll.EtaleFundamentalGroups.Tame.MarkedAbelJacobiPrimaryMap

/-! # Valuation reduction of the original tame Abel–Jacobi Tate map -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Tame GoodReductionJacobian NeronModelInfra
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.GeometricFundamentalGroup

attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong
attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

section Valuation

variable {R K : Type} [CommRing R] [IsDomain R] [HenselianLocalRing R]
  [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Field K] [IsSepClosed K] [CharZero K] [Algebra R K]
  {C J : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyConnected c]
  {j : J ⟶ Spec (.of R)} [IsProper j] [Smooth j] [GeometricallyConnected j]
  (G : RelativeGroupLaw R j) (hc : G.IsCommutative)
  (V : ValuationSubring K) [Algebra R V] [IsScalarTower R V K]
  [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
  [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  (mark : SchemeHomOver (𝟙 (Spec (.of R))) c)
  (aj : SchemeHomOver c j) (haj : mark.val ≫ aj.val = (G.one (𝟙 (Spec (.of R)))).val)
  (p : ℕ) [Fact p.Prime]

local notation "genericMark" => markedProperFiberPoint c mark (Spec.algebraMap R K)
local notation "genericUnit" => Subtype.val (RelativeGroupLaw.one
  (RelativeGroupLaw.baseChange (Spec.algebraMap R K) G) (𝟙 (Spec (CommRingCat.of K))))
local notation "genericAJ" => properFamilyFiberMap c j (Subtype.val aj) (Subtype.property aj)
  (Spec.algebraMap R K)

section Open

variable {Uη : Scheme} [IsIntegral Uη] [IsIntegral (Limits.pullback c (completeGenericBaseMap R K))]
  {L : Type} [Field L] [IsSepClosed L]
  (jη : Uη ⟶ Limits.pullback c (completeGenericBaseMap R K)) [IsOpenImmersion jη]
  (xη : Spec (.of L) ⟶ Uη) (yη : Spec (.of L) ⟶ Limits.pullback c (completeGenericBaseMap R K))
  (hη : xη ≫ jη = yη) (r : fiber yη ≅ fiber genericMark)

local notation "tameGenericGroup" => π₁ᵗ(pullback.snd c (completeGenericBaseMap R K), jη, xη)

/-- The composite of original Abel–Jacobi monodromy with valuation reduction. -/
def tameGenericMarkedAbelJacobiTateReduction (path : fiber yη ≅ fiber genericMark) :
    tameGenericGroup →ₜ*
      Multiplicative (TateModule p (G.AlgPoints hc (IsLocalRing.ResidueField V))) := by
  let a : tameGenericGroup →ₜ* π₁ᵉᵗ(genericUnit) := by
    exact @tameGenericMarkedAbelJacobiHom R K _ _ _ _ C J c _ j G mark aj haj
      Uη _ _ L _ _ jη _ xη yη hη path
  let tate := originalPrimePowerTateHom (Ω := K) G hc p
  let red : Multiplicative (TateModule p (G.AlgPoints hc K)) →ₜ*
      Multiplicative (TateModule p (G.AlgPoints hc (IsLocalRing.ResidueField V))) :=
    ⟨(valuationTateSpecialization V G hc p).toAddMonoidHom.toMultiplicative,
      TateModule.continuous_primePowerMap p (valuationSpecialization V G hc)⟩
  exact (red.comp tate).comp a

end Open
end Valuation
end AnabelianGeometry.GeometricFundamentalGroup
