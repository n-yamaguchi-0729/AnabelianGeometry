/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.KernelLaw
public import Nyll.AbelianVarieties.Tate.FiniteTorsion

/-! # The additive point comparison for multiplication kernels -/

@[expose] public section

open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)}
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative)
variable (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T'] (n : ℕ+)

/-- The actual kernel point attached to a torsion element retains the
underlying point of the original group law. -/
theorem schemeKerPointToBase_torsionLevel (x : ProCGroups.torsionLevel (G.AlgPoints hc T) n) :
    G.schemeKerPointToBase n (Spec.algebraMap R T)
      (G.torsionLevelEquivAlgSchemeKerPoints hc T n x) = AlgPoints.toPoint x.val := by
  apply Subtype.ext
  exact G.torsionLevelEquivAlgSchemeKerPoints_comp_fst hc T n x

/-- The existing comparison with points of the multiplication kernel is an
additive equivalence for its inherited group law. -/
noncomputable def torsionLevelEquivKernelAlgPoints :
    ProCGroups.torsionLevel (G.AlgPoints hc T) n ≃+
      (G.schemeKerLaw hc n).AlgPoints (IsCommutative.schemeKerLaw G hc n) T where
  toEquiv := (G.torsionLevelEquivAlgSchemeKerPoints hc T n).trans AlgPoints.equivPoint.symm
  map_add' x y := by
    apply AlgPoints.toPoint_injective
    rw [AlgPoints.toPoint_add]
    apply G.schemeKerPointToBase_injective n (Spec.algebraMap R T)
    change G.schemeKerPointToBase n (Spec.algebraMap R T)
        (G.torsionLevelEquivAlgSchemeKerPoints hc T n (x + y)) =
      G.schemeKerPointToBase n (Spec.algebraMap R T)
        ((G.schemeKerLaw hc n).mul (Spec.algebraMap R T)
          (G.torsionLevelEquivAlgSchemeKerPoints hc T n x)
          (G.torsionLevelEquivAlgSchemeKerPoints hc T n y))
    rw [schemeKerPointToBase_mul, schemeKerPointToBase_torsionLevel,
      schemeKerPointToBase_torsionLevel, schemeKerPointToBase_torsionLevel]
    exact AlgPoints.toPoint_add x.val y.val

/-- The additive comparison commutes with scalar maps on its two actual
algebra-valued point groups. -/
theorem torsionLevelEquivKernelAlgPoints_map (a : T →ₐ[R] T')
    (x : ProCGroups.torsionLevel (G.AlgPoints hc T) n)
    (y : ProCGroups.torsionLevel (G.AlgPoints hc T') n) (hy : y.val = AlgPoints.map a x.val) :
    G.torsionLevelEquivKernelAlgPoints hc T' n y =
      AlgPoints.map a (G.torsionLevelEquivKernelAlgPoints hc T n x) := by
  apply AlgPoints.toPoint_injective
  apply Subtype.ext
  exact G.torsionLevelEquivAlgSchemeKerPoints_map hc a n x y hy

end GoodReductionJacobian.RelativeGroupLaw
