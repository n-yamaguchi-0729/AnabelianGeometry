/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Geometry.Curves.IsDomainTensorSections
public import Nyll.SchemeTheory.Morphisms.AffineChartCoefficientTensor
public import Nyll.SchemeTheory.RingTheory.Polynomial.AlgebraPolynomialIsUnitAevalImpEtaleLevelSet

/-! # The residue fibre of a positive degree coordinate -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.SmoothProperCurve

private theorem nonemptyCoordinate {R : Type u} [CommRing R] {C : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} {U : C.Opens} {x : Γ(C, U)} {m : ℕ}
    (rank : constantLevelRank c x m) (pos : 0 < m) (K : Type u) [Field K] [Algebra R K] :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U
    Nontrivial (K ⊗[R] Γ(C, U)) := by
  intro coeff
  have dim : 0 < Module.finrank K (coordinateLevel c x (0 : K)) :=
    by rw [(rank K 0).2.2]; exact pos
  have : Nontrivial (coordinateLevel c x (0 : K)) := Module.nontrivial_of_finrank_pos dim
  exact (Ideal.Quotient.mk_surjective (I := Ideal.span
    {(1 : K) ⊗ₜ[R] x - (0 : K) ⊗ₜ[R] (1 : Γ(C, U))})).nontrivial

theorem exists_polynomial_isUnit_aeval_imp_etale_levelSet
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 _) c)
    (U₀ : C.Opens) (hU₀ : IsAffineOpen U₀) (_hε : ∀ x : C, x ∈ U₀ ↔ x ∉ Set.range ε.val.base)
    (f : Γ(C, U₀)) (m : ℕ) (hm : IsUnit (m : R)) (hls : constantLevelRank c f m) :
    ∃ d : Polynomial R, (∃ j, IsUnit (d.coeff j)) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
        (s : S), IsUnit (Polynomial.aeval s d) →
          let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U₀
          Algebra.Etale S (coordinateLevel c f s) := by
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U₀
  have : Algebra.FinitePresentation R Γ(C, U₀) :=
    Algebra.FinitePresentation.of_finiteType.mp (affineChartSections_flat_finiteType c U₀ hU₀).2
  have pos : 0 < m := Nat.pos_of_ne_zero fun eq => hm.ne_zero (by rw [eq, Nat.cast_zero])
  have : IsDomain (IsLocalRing.ResidueField R ⊗[R] Γ(C, U₀)) :=
    isDomain_tensorProduct_sections_of_geometricallyIntegral c U₀ hU₀ _
      (nonemptyCoordinate hls pos _)
  exact Algebra.exists_polynomial_isUnit_aeval_imp_etale_levelSet R Γ(C, U₀) f m hm hls

end AlgebraicGeometry.SmoothProperCurve
