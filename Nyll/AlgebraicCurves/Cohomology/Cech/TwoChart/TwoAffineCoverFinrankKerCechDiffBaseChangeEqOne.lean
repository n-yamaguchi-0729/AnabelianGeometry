/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverToH0Bijective
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverBaseChangeIsosStructureSheaf
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! # Kernel and cokernel ranks on a two-chart fibre -/

@[expose] public section

universe u

open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

/-- The pair of comparison isomorphisms transports both numerical invariants.
Finiteness of the kernel can be transferred in either direction. -/
theorem fibreRanks {R : Type u} [CommRing R] {X : Scheme.{u}}
    (V : X.TwoAffineOpenCover) (f : X ⟶ Spec (.of R)) (K : Type u) [Field K] [Algebra R K] :
    let S := (V.pullback f K).structureSheafSections (Limits.pullback.snd f (specMap R K))
    let d := (V.structureSheafSections f).cechDiff.baseChange K
    (Module.Finite K (LinearMap.ker d) ↔ Module.Finite K S.H0) ∧
      Module.finrank K (LinearMap.ker d) = Module.finrank K S.H0 ∧
      Module.finrank K ((K ⊗[R] (V.cover f).A01) ⧸ LinearMap.range d) = Module.finrank K S.H1 := by
  obtain ⟨_, _, _, a, b, _⟩ := V.exists_baseChangeIsos_structureSheaf f K
  exact ⟨⟨fun finite => Module.Finite.equiv a, fun finite => Module.Finite.equiv a.symm⟩,
    a.finrank_eq, b.finrank_eq⟩

private theorem constantRank {L : Type u} [Field L] [IsAlgClosed L]
    {Y : Scheme.{u}} [IsIntegral Y] (U : Y.TwoAffineOpenCover) (p : Y ⟶ Spec (.of L))
    (finite : Module.Finite L (U.structureSheafSections p).H0) :
    Module.finrank L (U.structureSheafSections p).H0 = 1 := by
  let _ := algebraOfHom p ⊤
  let sections := LinearEquiv.ofBijective (U.toH0 p) (U.toH0_bijective p)
  have : Module.Finite L Γ(Y, ⊤) := Module.Finite.equiv sections.symm
  have : Algebra.IsIntegral L Γ(Y, ⊤) := Algebra.IsIntegral.of_finite L _
  let constants := LinearEquiv.ofBijective (Algebra.linearMap L Γ(Y, ⊤))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact (constants.trans sections).symm.finrank_eq.trans (Module.finrank_self L)

theorem finrank_ker_cechDiff_baseChange_eq_one
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    (hint : ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra R L],
      IsIntegral (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R L)))
    (hfin : ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra R L],
      Module.Finite L (LinearMap.ker ((𝒱.structureSheafSections c).cechDiff.baseChange L)))
    (K : Type u) [Field K] [Algebra R K] :
    Module.finrank K (LinearMap.ker ((𝒱.structureSheafSections c).cechDiff.baseChange K)) = 1 := by
  let L := AlgebraicClosure K
  have integral := hint L
  obtain ⟨finite, rank, _⟩ := 𝒱.fibreRanks c L
  exact (TwoChartCech.finrank_ker_baseChange_eq_of_field_extension
    (𝒱.structureSheafSections c).cechDiff K L).trans
    (rank.trans (constantRank (𝒱.pullback c L) (Limits.pullback.snd c (specMap R L))
      (finite.mp (hfin L))))

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
