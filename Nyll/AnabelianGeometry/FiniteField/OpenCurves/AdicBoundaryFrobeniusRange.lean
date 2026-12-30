/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.BoundaryFrobeniusPowers
public import Nyll.AnabelianGeometry.FiniteField.OpenCurves.AdicBoundaryResidues

import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# A scalar-power difference lands in actual proper integral H¹

The single period of the original finite boundary works at every coefficient
level. The original Kummer coordinates and cohomology projections intertwine
the actual inverse coefficient pullback. Finite residue exactness therefore
lifts its scalar-power difference to the actual compactification.
-/

@[expose] public section

universe uGeom uField

noncomputable section

open AlgebraicGeometry CategoryTheory Limits AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.FiniteEtale
open EtaleCohomology.Classical EtaleFundamentalGroups.Cohomology
open AnabelianGeometry.WeightFiltration
open scoped TensorProduct

namespace AnabelianGeometry.FiniteField

private theorem baseChange_pow_sub_mem_range
    {R S V W : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W) (Φ : Module.End R W) (r q : ℕ)
    (h : ∀ w, (Φ ^ r) w - q • w ∈ LinearMap.range f)
    (x : S ⊗[R] W) :
    (Φ.baseChange S ^ r) x - q • x ∈ LinearMap.range (f.baseChange S) := by
  let d : Module.End R W := Φ ^ r - q • 1
  have hd : LinearMap.range d ≤ LinearMap.range f := by
    rintro _ ⟨w, rfl⟩
    exact h w
  have hdS : LinearMap.range (d.baseChange S) ≤ LinearMap.range (f.baseChange S) := by
    rw [LinearMap.range_baseChange, LinearMap.range_baseChange]
    exact Submodule.baseChange_mono S hd
  have hd' : d.baseChange S = Φ.baseChange S ^ r - q • 1 := by
    change Module.End.baseChangeHom R S W (Φ ^ r - q • 1) = _
    rw [map_sub, map_pow, map_nsmul, map_one]
    rfl
  rw [hd'] at hdS
  exact hdS ⟨x, rfl⟩

/-- One positive scalar-power difference of the original inverse arithmetic
pullback has image in the actual integral H¹ of the compactification.
The period is constructed from the actual boundary, independently of ℓ-adic
coefficient levels; no boundary action or exactness hypothesis is assumed. -/
theorem exists_ellAdic_inverseCoefficient_difference_proper
    {k K : Type uGeom} {F : Type uField} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    [Algebra k K] [Algebra.IsAlgebraic k K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    {C U : Scheme.{uGeom}} (c : C ⟶ Spec (.of k)) (i : U ⟶ C)
    [IsIntegral (pullback (specMap k K) (i ≫ c))]
    [CompactSpace ↑(pullback (specMap k K) (i ≫ c))]
    (M : CurveModel K F) (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase)
    (j : pullback (specMap k K) (i ≫ c) ⟶ M.C) [IsOpenImmersion j]
    (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k K) =
      pullback.snd (specMap k K) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k K) (i ≫ c))
    {Ω : Type uGeom} [Field Ω] [Algebra (pullback (specMap k K) (i ≫ c)).functionField Ω]
    [IsSepClosed Ω] [IsSepClosure (pullback (specMap k K) (i ≫ c)).functionField Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) :
    let X := pullback (specMap k K) (i ≫ c)
    let θU := coefficientBaseChangeIso k K (i ≫ c)
      (FiniteField.frobeniusAlgEquivOfAlgebraic k K)
    ∃ r : ℕ+, ∀ a : ellAdicCohomology X ℓ 1,
      ∃ b : ellAdicCohomology M.C ℓ 1,
        ellAdicCohomologyPullback ℓ j 1 b =
          ((ellAdicCohomologyPullback ℓ θU.inv 1) ^ (r : ℕ)) a - Fintype.card k ^ (r : ℕ) • a := by
  intro X θU
  let geom := X.genericExtensionMorphism Ω
  obtain ⟨r, hr⟩ := exists_finiteResidue_inverseCoefficientFrobenius_period
    c i M eC heC j hj hproj hbase (Ω := Ω)
  refine ⟨r, fun a => ?_⟩
  apply (ellAdic_exists_compactificationPullback_iff_residue_zero M j hj geom ℓ hℓ _).mpr
  intro n
  rw [map_sub, map_nsmul, sub_eq_zero]
  let m : ℕ+ := ⟨ℓ ^ (n + 1), pow_pos (Fact.out : ℓ.Prime).pos _⟩
  have hm : IsUnit ((m : ℕ) : K) := by
    change IsUnit ((ℓ ^ (n + 1) : ℕ) : K)
    rw [Nat.cast_pow]
    exact hℓ.pow (n + 1)
  let T : FiniteKummerH1 K X m → FiniteKummerH1 K X m :=
    constantCohomologyPullback θU.inv
      (AddCommGrpCat.of (Additive (rootsOfUnity (m : ℕ) K))) 1
  let R : ellAdicCohomology X ℓ 1 → FiniteKummerH1 K X m := fun x =>
    finiteLevelKummerEquiv K X ℓ hℓ n 1 (ellAdicProjection X ℓ 1 n x)
  let Φ := ellAdicCohomologyPullback ℓ θU.inv 1
  have hR : Function.Semiconj R Φ T := fun x =>
    finiteLevelKummerEquiv_pullback K θU.inv ℓ hℓ n 1 (ellAdicProjection X ℓ 1 n x)
  have hp : R ((Φ ^ (r : ℕ)) a) = (T^[r]) (R a) :=
    (congrArg R (pow_apply_eq_iterate Φ (r : ℕ) a)).trans (hR.iterate_right (r : ℕ) a)
  change finiteResidue M m j hj hm geom (R ((Φ ^ (r : ℕ)) a)) =
    Fintype.card k ^ (r : ℕ) • finiteResidue M m j hj hm geom (R a)
  funext v
  exact (congrArg (fun z => finiteResidue M m j hj hm geom z v) hp).trans
    (hr m hm (R a) v)

/-- The same constructed boundary period works in the actual rational
cohomology. Scalar extension preserves the proved image inclusion. -/
theorem exists_rationalEllAdic_inverseCoefficient_difference_proper
    {k K : Type uGeom} {F : Type uField} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    [Algebra k K] [Algebra.IsAlgebraic k K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    {C U : Scheme.{uGeom}} (c : C ⟶ Spec (.of k)) (i : U ⟶ C)
    [IsIntegral (pullback (specMap k K) (i ≫ c))]
    [CompactSpace ↑(pullback (specMap k K) (i ≫ c))]
    (M : CurveModel K F) (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase)
    (j : pullback (specMap k K) (i ≫ c) ⟶ M.C) [IsOpenImmersion j]
    (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k K) =
      pullback.snd (specMap k K) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k K) (i ≫ c))
    {Ω : Type uGeom} [Field Ω] [Algebra (pullback (specMap k K) (i ≫ c)).functionField Ω]
    [IsSepClosed Ω] [IsSepClosure (pullback (specMap k K) (i ≫ c)).functionField Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) :
    let X := pullback (specMap k K) (i ≫ c)
    let θU := coefficientBaseChangeIso k K (i ≫ c)
      (FiniteField.frobeniusAlgEquivOfAlgebraic k K)
    ∃ r : ℕ+, ∀ a : rationalEllAdicCohomology ℓ X 1,
      ((rationalEllAdicCohomologyPullback ℓ θU.inv 1) ^ (r : ℕ)) a -
          Fintype.card k ^ (r : ℕ) • a ∈
        LinearMap.range (rationalEllAdicCohomologyPullback ℓ j 1) := by
  intro X θU
  obtain ⟨r, hr⟩ := exists_ellAdic_inverseCoefficient_difference_proper
    c i M eC heC j hj hproj hbase (Ω := Ω) ℓ hℓ
  let Φ := ellAdicCohomologyPullback ℓ θU.inv 1
  exact ⟨r, baseChange_pow_sub_mem_range (S := ℚ_[ℓ]) (ellAdicCohomologyPullback ℓ j 1) Φ
    (r : ℕ) (Fintype.card k ^ (r : ℕ)) hr⟩

end AnabelianGeometry.FiniteField
