/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.ValuationSpecialization
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.TowerPointComparison

/-! # Base change of the original Tate representation of valuation inertia -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R F K : Type u} [CommRing R] [Field F] [Field K]
  [Algebra R F] [Algebra R K] [Algebra F K] [IsScalarTower R F K]
  {J : Scheme.{u}} {j : J ⟶ Spec (.of R)}
  (G : RelativeGroupLaw R j) (hc : G.IsCommutative)
  (p : ℕ) [Fact p.Prime] (V : ValuationSubring K)

local notation "Gfrac" => RelativeGroupLaw.baseChange (Spec.algebraMap R F) G
local notation "hcfrac" => IsCommutative.baseChange (Spec.algebraMap R F) hc

/-- The original Tate points and the fraction-field Tate points carry the
same action of the same valuation inertia automorphism. -/
theorem valuationInertiaTateRepresentation_apply_baseChange
    (d : V.inertiaSubgroup F) (x : TateModule p (RelativeGroupLaw.AlgPoints Gfrac hcfrac K)) :
    let E : RelativeGroupLaw.AlgPoints Gfrac hcfrac K ≃+ G.AlgPoints hc K :=
      G.algPointsBaseChangeEquivOfTower hc
    let σ : K ≃ₐ[F] K := d.val.val
    TateModule.congr p E (TateModule.map p (AlgPoints.map σ.toAlgHom) x) =
      valuationInertiaTateRepresentation V G hc F p d (TateModule.congr p E x) := by
  intro E σ
  apply Subtype.ext
  funext n
  change E (AlgPoints.map σ.toAlgHom ((x : ℕ → RelativeGroupLaw.AlgPoints Gfrac hcfrac K) n)) =
    AlgPoints.map (σ.toAlgHom.restrictScalars R)
      (E ((x : ℕ → RelativeGroupLaw.AlgPoints Gfrac hcfrac K) n))
  exact G.algPointsBaseChangeEquivOfTower_map hc σ.toAlgHom _

end GoodReductionJacobian.RelativeGroupLaw
