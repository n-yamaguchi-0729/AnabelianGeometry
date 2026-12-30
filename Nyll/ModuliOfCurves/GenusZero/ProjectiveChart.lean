/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ArithmeticProjectiveLine.Sections.TwoSectionComplement
public import Nyll.ModuliOfCurves.GenusZero.ParameterRing

/-!
# The normalized parameter scheme inside the projective line

Over an arbitrary affine base the normalized fourth coordinate belongs
to the complement of the three standard linear equations in Proj. The
comparison is an isomorphism over the base, constructed from the range
of the usual affine chart.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.GenusZero

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open ArithmeticProjectiveLine Configuration
open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]

local notation "S" => Spec (CommRingCat.of R)
local notation "A" => CommRingCat.of (Polynomial R)
local notation "d" => (Polynomial.X * (Polynomial.X - 1) : Polynomial R)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) R

/-- Remove the three equations for infinity, zero and one in Proj. -/
def frameComplement : (ProjectiveLine R).Opens :=
  infinityComplement R ⊓ (Proj.basicOpen 𝒜 (linearSectionEquation (0 : R) 1) ⊓
    Proj.basicOpen 𝒜 (linearSectionEquation (1 : R) 1))

theorem standardChart_over :
    standardChartEmbedding R ≫ π R 1 = Spec.map (CommRingCat.ofHom Polynomial.C) := by
  let e := (standardChartEquiv R).symm
  have he : e.toRingHom.comp (algebraMap R _) = algebraMap R (Polynomial R) :=
    RingHom.ext e.commutes
  change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Proj.awayι 𝒜 (MvPolynomial.X 1) (X_mem_one R 1 1) one_pos) ≫ _ = _
  rw [Category.assoc, awayι_comp_π, ← Spec.map_comp, ← CommRingCat.ofHom_comp, he]
  rfl

/-- The principal open in the affine chart maps into the projective line. -/
def parameterEmbedding : (parameterSpectrum R).left ⟶ ProjectiveLine R :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial R) (Localization.Away d))) ≫
    standardChartEmbedding R

instance : IsOpenImmersion (parameterEmbedding R) := by
  unfold parameterEmbedding
  infer_instance

theorem parameterEmbedding_over :
    parameterEmbedding R ≫ π R 1 = (parameterSpectrum R).hom := by
  rw [parameterEmbedding, Category.assoc, standardChart_over]
  rfl

theorem parameterEmbedding_opensRange :
    (parameterEmbedding R).opensRange = frameComplement R := by
  have h : standardChartEmbedding R ⁻¹ᵁ
      (Proj.basicOpen 𝒜 (linearSectionEquation (0 : R) 1) ⊓
        Proj.basicOpen 𝒜 (linearSectionEquation (1 : R) 1)) = PrimeSpectrum.basicOpen d := by
    rw [Scheme.Hom.preimage_inf, standardChartEmbedding_preimage_linearSection,
      standardChartEmbedding_preimage_linearSection, map_one, map_zero, one_mul, sub_zero,
      PrimeSpectrum.basicOpen_mul]
    rfl
  unfold parameterEmbedding frameComplement
  rw [Scheme.Hom.opensRange_comp, Scheme.Hom.opensRange_localizationAway (R := A) d]
  change standardChartEmbedding R ''ᵁ PrimeSpectrum.basicOpen d = _
  rw [← h, Scheme.Hom.image_preimage_eq_opensRange_inf, standardChartEmbedding_opensRange]

/-- Over the coefficient ring this localized affine scheme is the complement in Proj. -/
def frameComplementIso :
    openPart (Over.mk (π R 1)) (frameComplement R) ≅ parameterSpectrum R := by
  let E := IsOpenImmersion.isoOfRangeEq (frameComplement R).ι (parameterEmbedding R) (by
    rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange, parameterEmbedding_opensRange])
  refine Over.isoMk E ?_
  change E.hom ≫ (parameterSpectrum R).hom = (frameComplement R).ι ≫ π R 1
  rw [← parameterEmbedding_over, ← Category.assoc]
  exact congrArg (· ≫ π R 1) (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _)

/-- The normalized one-label configuration is the three-section complement. -/
def projectiveChartIso :
    normalized S (Fin 1) ≅ openPart (Over.mk (π R 1)) (frameComplement R) :=
  fourPointIso R ≪≫ (frameComplementIso R).symm

end Nyll.ModuliOfCurves.GenusZero
