/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.FiniteFlatTorsionReduction
public import Nyll.SchemeTheory.Affine.FiniteSchemeAlgebra

/-!
# Prime-to-residue-characteristic torsion without ambient properness

The finite kernel supplies integral extensions. Invertibility of the
multiplication index gives uniqueness of lifts under residue reduction.
The group scheme itself may have a torus part.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra ProCGroups

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R Ω : Type u} [CommRing R] [Field Ω] (V : ValuationSubring Ω)
variable [Algebra R V] [Algebra R Ω] [IsScalarTower R V Ω]
variable [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
variable {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)}
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (n : ℕ+)
variable [IsFinite (G.schemeKerStr n)]

local notation "κ" => IsLocalRing.ResidueField V

/-- The residue torsion map is onto for every finite flat multiplication
kernel, including the p-primary kernels. -/
theorem torsionValuationReduction_surjective [IsAlgClosed Ω] [Flat (G.schemeKerStr n)] :
    Function.Surjective (torsionValuationReduction V G hc n) := by
  intro y
  let e := G.torsionLevelEquivKernelAlgPoints hc κ n
  let eV := G.torsionLevelEquivKernelAlgPoints hc (↥V) n
  obtain ⟨a, ha⟩ := SchemeTheory.Affine.FiniteScheme.exists_valuationPointLift
    V (G.schemeKerStr n) (AlgPoints.toPoint (e y))
  let z := eV.symm (AlgPoints.ofPoint a)
  let i := IsScalarTower.toAlgHom R V Ω
  let r := IsScalarTower.toAlgHom R V κ
  refine ⟨torsionLevelMap (AlgPoints.map i) n z, ?_⟩
  rw [torsionValuationReduction_map]
  apply e.injective
  rw [G.torsionLevelEquivKernelAlgPoints_map hc (↥V) κ n r z _ rfl]
  change AlgPoints.map r (eV (eV.symm (AlgPoints.ofPoint a))) = e y
  rw [eV.apply_symm_apply]
  apply AlgPoints.toPoint_injective
  exact Subtype.ext ha

variable [IsLocalRing R] [LocallyOfFiniteType f]

/-- A pair of integral torsion points with the same reduction coincides
when the degree is invertible on the base. -/
theorem torsionValuationReduction_injective (hn : IsUnit ((n : ℕ) : R)) :
    Function.Injective (torsionValuationReduction V G hc n) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := (torsionLevelMap_valuation_bijective V G hc n).surjective x
  obtain ⟨b, rfl⟩ := (torsionLevelMap_valuation_bijective V G hc n).surjective y
  rw [torsionValuationReduction_map, torsionValuationReduction_map] at hxy
  have : FormallyUnramified (G.schemeNsmul n) :=
    formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing G hc n hn
  have : LocallyOfFiniteType (G.schemeNsmul n) := by
    have : LocallyOfFiniteType (G.schemeNsmul n ≫ f) := by
      rw [G.schemeNsmul_over]
      infer_instance
    exact locallyOfFiniteType_of_comp _ f
  apply congrArg
  apply Subtype.ext
  apply AlgPoints.toPoint_injective
  apply Subtype.ext
  refine AlgebraicGeometry.eq_of_comp_eq_of_isOpenImmersion_diagonal
    (G.schemeNsmul n) (O := V) (a := (AlgPoints.toPoint a.val).val)
    (b := (AlgPoints.toPoint b.val).val) ?_ ?_
  · have ha : (n : ℕ) • a.val = 0 := a.property
    have hb : (n : ℕ) • b.val = 0 := b.property
    rw [← G.nsmul_point_coe, ← G.nsmul_point_coe, ← AlgPoints.toPoint_nsmul,
      ← AlgPoints.toPoint_nsmul, ha, hb]
  · exact congrArg (fun z : torsionLevel (G.AlgPoints hc κ) n =>
      (AlgPoints.toPoint z.val).val) hxy

/-- The actual prime-to-p specialization is an isomorphism at finite level. -/
def torsionValuationReductionEquiv [IsAlgClosed Ω] [Flat (G.schemeKerStr n)]
    (hn : IsUnit ((n : ℕ) : R)) :
    torsionLevel (G.AlgPoints hc Ω) n ≃+ torsionLevel (G.AlgPoints hc κ) n :=
  AddEquiv.ofBijective (torsionValuationReduction V G hc n)
    ⟨torsionValuationReduction_injective V G hc n hn,
      torsionValuationReduction_surjective V G hc n⟩

end GoodReductionJacobian.RelativeGroupLaw
