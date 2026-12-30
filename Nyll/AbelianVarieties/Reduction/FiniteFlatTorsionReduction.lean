/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.KernelPointComparison
public import Nyll.AbelianVarieties.Reduction.ValuationSpecialization
public import Nyll.ProCGroups.Abelian.CoprimeTorsion

/-!
# Reduction on the actual multiplication kernels

Finiteness of the kernel suffices to extend each torsion point over the
valuation ring. The ambient group scheme need not be proper. Reduction is
compatible with all transition maps in the full Tate module.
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
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative)

local notation "κ" => IsLocalRing.ResidueField V

/-- The specialization of actual torsion points, using the finite group
scheme representing the multiplication kernel. -/
def torsionValuationReduction (n : ℕ+) [IsFinite (G.schemeKerStr n)] :
    torsionLevel (G.AlgPoints hc Ω) n →+ torsionLevel (G.AlgPoints hc κ) n :=
  (G.torsionLevelEquivKernelAlgPoints hc κ n).symm.toAddMonoidHom.comp
    ((valuationSpecialization V (G.schemeKerLaw hc n)
      (IsCommutative.schemeKerLaw G hc n)).comp
        (G.torsionLevelEquivKernelAlgPoints hc Ω n).toAddMonoidHom)

omit [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)] in
/-- Finiteness of the multiplication kernel gives a unique integral lift
at the same torsion level. -/
theorem torsionLevelMap_valuation_bijective (n : ℕ+) [IsFinite (G.schemeKerStr n)] :
    Function.Bijective (torsionLevelMap (AlgPoints.map (L := G) (hc := hc)
      (IsScalarTower.toAlgHom R V Ω)) n) := by
  let i := IsScalarTower.toAlgHom R V Ω
  let e := G.torsionLevelEquivKernelAlgPoints hc (↥V) n
  let e' := G.torsionLevelEquivKernelAlgPoints hc Ω n
  let g := valuationPointEquiv V (G.schemeKerLaw hc n) (IsCommutative.schemeKerLaw G hc n)
  have he : torsionLevelMap (AlgPoints.map (L := G) (hc := hc) i) n =
      ((e.trans g).trans e'.symm).toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro x
    apply e'.injective
    change e' _ = e' (e'.symm (g (e x)))
    rw [e'.apply_symm_apply]
    exact G.torsionLevelEquivKernelAlgPoints_map hc (↥V) Ω n i x _ rfl
  rw [he]
  exact ((e.trans g).trans e'.symm).bijective

/-- An integral torsion point specializes by applying the original residue
homomorphism to its coordinates. -/
theorem torsionValuationReduction_map (n : ℕ+) [IsFinite (G.schemeKerStr n)]
    (x : torsionLevel (G.AlgPoints hc V) n) :
    torsionValuationReduction V G hc n
        (torsionLevelMap (AlgPoints.map (IsScalarTower.toAlgHom R V Ω)) n x) =
      torsionLevelMap (AlgPoints.map (IsScalarTower.toAlgHom R V κ)) n x := by
  let i := IsScalarTower.toAlgHom R V Ω
  let r := IsScalarTower.toAlgHom R V κ
  let e := G.torsionLevelEquivKernelAlgPoints hc κ n
  apply e.injective
  change e (e.symm (valuationSpecialization V (G.schemeKerLaw hc n)
    (IsCommutative.schemeKerLaw G hc n)
      (G.torsionLevelEquivKernelAlgPoints hc Ω n (torsionLevelMap (AlgPoints.map i) n x)))) = _
  rw [e.apply_symm_apply, G.torsionLevelEquivKernelAlgPoints_map hc (↥V) Ω n i x _ rfl,
    valuationSpecialization_map]
  exact (G.torsionLevelEquivKernelAlgPoints_map hc (↥V) κ n r x _ rfl).symm

/-- For a proper ambient group the finite-kernel construction agrees with
specializing the underlying point. -/
theorem torsionValuationReduction_eq_of_proper [IsProper f] (n : ℕ+)
    [IsFinite (G.schemeKerStr n)] (x : torsionLevel (G.AlgPoints hc Ω) n) :
    (torsionValuationReduction V G hc n x).val = valuationSpecialization V G hc x.val := by
  obtain ⟨z, rfl⟩ := (torsionLevelMap_valuation_bijective V G hc n).surjective x
  rw [torsionValuationReduction_map]
  exact (valuationSpecialization_map V G hc z.val).symm

/-- Every transition between finite multiplication kernels commutes with
reduction, including multiplication by the residue characteristic. -/
theorem torsionValuationReduction_transition (n m : ℕ+)
    [IsFinite (G.schemeKerStr n)] [IsFinite (G.schemeKerStr (↑(n * m) : ℕ))]
    (x : torsionLevel (G.AlgPoints hc Ω) (n * m)) :
    torsionTransition _ n m (torsionValuationReduction V G hc (n * m) x) =
      torsionValuationReduction V G hc n (torsionTransition _ n m x) := by
  obtain ⟨z, rfl⟩ := (torsionLevelMap_valuation_bijective V G hc (n * m)).surjective x
  let i := IsScalarTower.toAlgHom R V Ω
  let r := IsScalarTower.toAlgHom R V κ
  have hi : torsionTransition _ n m (torsionLevelMap (AlgPoints.map i) (n * m) z) =
      torsionLevelMap (AlgPoints.map i) n (torsionTransition _ n m z) :=
    Subtype.ext (map_nsmul (AlgPoints.map i) (m : ℕ) z.val).symm
  rw [torsionValuationReduction_map, hi, torsionValuationReduction_map]
  exact Subtype.ext (map_nsmul (AlgPoints.map r) (m : ℕ) z.val).symm

end GoodReductionJacobian.RelativeGroupLaw
