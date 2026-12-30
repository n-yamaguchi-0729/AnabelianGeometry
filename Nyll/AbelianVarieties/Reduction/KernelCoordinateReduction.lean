/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.ValuationSpecialization
public import Nyll.AbelianVarieties.Tate.FiniteTorsion
public import Nyll.SchemeTheory.FiniteEtale.Algebra.PointSpecialization
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Specialization in the actual affine coordinates of a multiplication kernel -/

@[expose] public section

open AlgebraicGeometry CategoryTheory NeronModelInfra WithConv

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R Ω H : Type u} [CommRing R] [Field Ω] [CommRing H] [HopfAlgebra R H]
variable [Algebra.IsIntegral R H]
variable (V : ValuationSubring Ω) [Algebra R V] [Algebra R Ω] [IsScalarTower R V Ω]
variable [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
variable {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} [IsProper f]
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (n : ℕ+)

/-- The unique integral Hopf coordinate extension of a geometric point of a
multiplication kernel reduces to the counit when the original point reduces to zero. -/
theorem kernelCoordinate_residue_eq_counit
    (E : ∀ (T : Type u) [CommRing T] [Algebra R T],
      Additive (WithConv (H →ₐ[R] T)) ≃+ ProCGroups.torsionLevel (G.AlgPoints hc T) n)
    (hE : ∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (σ : T →ₐ[R] T') (φ : WithConv (H →ₐ[R] T)),
      (E T' (Additive.ofMul (WithConv.toConv (σ.comp φ.ofConv)))).val =
        AlgPoints.map σ (E T (Additive.ofMul φ)).val)
    (φ : WithConv (H →ₐ[R] Ω))
    (hφ : valuationSpecialization V G hc (E Ω (Additive.ofMul φ)).val = 0) (a : H) :
    IsLocalRing.residue V (SchemeTheory.integralPointLift R V Ω H φ.ofConv a) =
      IsLocalRing.residue V (algebraMap R V (Bialgebra.counitAlgHom R H a)) := by
  let K₀ := IsLocalRing.ResidueField V
  let η := IsScalarTower.toAlgHom R V Ω
  let r := IsScalarTower.toAlgHom R V K₀
  let φV := SchemeTheory.integralPointLift R V Ω H φ.ofConv
  have hη : η.comp φV = φ.ofConv := AlgHom.ext fun b ↦
    SchemeTheory.integralPointLift_evaluation R V Ω H φ.ofConv b
  have hg := hE V Ω η (toConv φV)
  change (E Ω (Additive.ofMul (toConv (η.comp φV)))).val =
    AlgPoints.map η (E V (Additive.ofMul (toConv φV))).val at hg
  rw [hη, toConv_ofConv] at hg
  have hr := hE V K₀ r (toConv φV)
  change (E K₀ (Additive.ofMul (toConv (r.comp φV)))).val =
    AlgPoints.map r (E V (Additive.ofMul (toConv φV))).val at hr
  have hz : E K₀ (Additive.ofMul (toConv (r.comp φV))) = 0 := by
    apply Subtype.ext
    change (E K₀ (Additive.ofMul (toConv (r.comp φV)))).val = 0
    rw [hr, ← valuationSpecialization_map V G hc, ← hg]
    exact hφ
  have h1 : toConv (r.comp φV) = 1 := congrArg Additive.toMul
    ((E K₀).injective (hz.trans (map_zero (E K₀)).symm))
  have he := congrArg (fun t : WithConv (H →ₐ[R] K₀) ↦ t a) h1
  change r (φV a) = (1 : WithConv (H →ₐ[R] K₀)) a at he
  rw [AlgHom.convOne_apply] at he
  exact he.trans (r.commutes (Bialgebra.counitAlgHom R H a)).symm

end GoodReductionJacobian.RelativeGroupLaw
