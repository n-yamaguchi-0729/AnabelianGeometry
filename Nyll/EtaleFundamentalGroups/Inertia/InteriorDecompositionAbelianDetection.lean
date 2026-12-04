/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.InteriorArtinDetection
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverSourceRayGroups
public import Nyll.EtaleFundamentalGroups.Inertia.InteriorFirstCoverDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverRationalPointOrbits
public import Nyll.ProCGroups.Abelian.MarkedLocalDetection
public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDecomposition

/-!
# Interior decomposition groups detect the original full abelian map

The actual first-cover decomposition has trivial arithmetic kernel at
every original closed interior point. Its arithmetic label therefore
identifies each element, even when two decomposition images are only
conjugate. Actual local reciprocity and finite-boundary approximation then
give equality on the whole arithmetic abelianization, including all wild
boundary directions.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve SchemeTheory LocalClassFieldTheory TopologicalSpace
open ProCGroups.Abelian
open scoped IsMulCommutative

namespace EtaleFundamentalGroups.Inertia

open EtaleFundamentalGroups.Tame

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

section LocalArtinMembership

attribute [local instance] FunctionField.placeAmbientAlgebra FunctionField.placeAmbientTower

/-- An original local Artin element belongs to the native absolute decomposition
image of the same prime. The coefficient comparison is proved before specializing
its fraction field to a scheme function field. -/
private theorem placeAbsoluteArtin_mem_nativeDecomposition
    (k F : Type) [Field k] [Finite k] [Field F] [Algebra k F]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FunctionField k F] [HasPrincipalDivisors k F]
    (v : Place k F)
    (R : Ideal (normalizationCommAlgCat v.toValuationSubring (SeparableClosure F)))
    (hRprime : R.IsPrime)
    (hROver : R.LiesOver (IsLocalRing.maximalIdeal v.toValuationSubring))
    (u : v.adicCompletionˣ) :
    FunctionField.placeAbsoluteArtin v u ∈ FunctionField.placeAbsoluteDecomposition v R := by
  let r : Ideal (integralClosure v.toValuationSubring (SeparableClosure F)) := R
  have hrPrime : r.IsPrime := hRprime
  have hrOver : r.LiesOver (IsLocalRing.maximalIdeal v.toValuationSubring) := hROver
  have hClosureInferred :=
    @FunctionField.placeAbsoluteArtin_closure_eq_decomposition
      k F ‹Field k› ‹Finite k› ‹Field F› ‹Algebra k F›
      ‹Algebra (RatFunc k) F› ‹IsScalarTower k (RatFunc k) F›
      ‹FunctionField k F› ‹HasPrincipalDivisors k F› v r hrPrime hrOver
  have hClosure : (FunctionField.placeAbsoluteArtin v).range.topologicalClosure =
      FunctionField.placeAbsoluteDecomposition v r := hClosureInferred
  have hmem : FunctionField.placeAbsoluteArtin v u ∈
      (FunctionField.placeAbsoluteArtin v).range.topologicalClosure :=
    Subgroup.le_topologicalClosure _ ⟨u, rfl⟩
  exact Eq.mp (congrArg
    (fun D : Subgroup (localAbsoluteAbelianProfinite F) =>
      FunctionField.placeAbsoluteArtin v u ∈ D) hClosure) hmem

end LocalArtinMembership

/-- Equality after a surjective original group map detects the induced
isomorphisms on topological abelianizations. -/
private theorem abelianized_equiv_eq_of_surjective_precomp
    {G : Type*} {P : Type*} {Q : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (q : G →ₜ* P) (hq : Function.Surjective q) (e f : P ≃ₜ* Q)
    (hcomp :
      (ContinuousMonoidHom.toContinuousMonoidHom (TopologicalAbelianization.congr e)).comp
          (TopologicalAbelianization.map q) =
        (ContinuousMonoidHom.toContinuousMonoidHom (TopologicalAbelianization.congr f)).comp
          (TopologicalAbelianization.map q)) :
    TopologicalAbelianization.congr e = TopologicalAbelianization.congr f := by
  apply ContinuousMulEquiv.ext
  intro a
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_map_of_surjective q hq a
  exact DFunLike.congr_fun hcomp g

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsAlgClosed κ] [IsSepClosure k κ]
  {X U : Scheme} [IsIntegral X] [IsNormalIntegral X]
  [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "Ω" => SeparableClosure U.functionField
local notation "p" => U.fromSpecStalk (genericPoint U)
local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "P" => ArithmeticFirstQuotient
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (arithmeticFundamentalGroupHom k κ (j ≫ c)
      (U.genericExtensionMorphism (SeparableClosure U.functionField)))))

variable {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (π' : Q →ₜ* Gal(κ/k))
  (e f : ArithmeticFirstQuotient
    (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
      (arithmeticFundamentalGroupHom k κ (j ≫ c)
        (U.genericExtensionMorphism (SeparableClosure U.functionField))))) ≃ₜ* Q)
  (he : ∀ a, π' (e a) = arithmeticFirstProjection
    (arithmeticFundamentalGroupHom k κ (j ≫ c)
      (U.genericExtensionMorphism (SeparableClosure U.functionField))) a)
  (hf : ∀ a, π' (f a) = arithmeticFirstProjection
    (arithmeticFundamentalGroupHom k κ (j ≫ c)
      (U.genericExtensionMorphism (SeparableClosure U.functionField))) a)

omit [IsNormalIntegral X] in
include he hf in
/-- The same arithmetic marking and conjugate images of every actual
interior decomposition group force equality on full abelianizations. -/
theorem firstCover_abelianEquiv_eq_of_interior_decomposition
    (hconj : ∀ x : FirstCoverNormalizationPoint j Ω π,
      IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X) →
      firstCoverNormalizationBase j Ω π x ∈ Set.range j →
      ∃ b : Q,
        ((MulAction.stabilizer P x).map e.toMonoidHom).map
            (MulAut.conj b).toMonoidHom =
          (MulAction.stabilizer P x).map f.toMonoidHom) :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
      TopologicalAbelianization.congr e = TopologicalAbelianization.congr f := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
  classical
  have : IsMulCommutative Gal(κ/k) :=
    GaloisCohomology.galois_isMulCommutative_of_finite_base k κ
  let q : Gal(Ω/F) →ₜ* P :=
    (arithmeticFirstMk (π).toMonoidHom.ker).comp (fieldSourceAbsoluteGaloisHom F Ω p)
  have hq : Function.Surjective q :=
    (QuotientGroup.mk'_surjective (arithmeticFirstKernel (π).toMonoidHom.ker)).comp
      (fieldSourceAbsoluteGaloisHom_surjective F Ω p)
  let A := ContinuousMonoidHom.toContinuousMonoidHom (TopologicalAbelianization.congr e)
  let B := ContinuousMonoidHom.toContinuousMonoidHom (TopologicalAbelianization.congr f)
  let S := (openSourceBoundaryPlaces_finite c j).toFinset
  have hsource : A.comp (TopologicalAbelianization.map q) =
      B.comp (TopologicalAbelianization.map q) := by
    apply FunctionField.absoluteAbelianHom_ext_interiorArtin S
    intro v hv u
    obtain ⟨y, rfl⟩ := (openSourcePlaceEquiv c j).surjective v
    obtain ⟨x, hx⟩ := firstCoverNormalizationBase_surjective j Ω π y.val
    have hclosed : IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X) := by
      rw [hx]
      exact mem_closedPoints_iff.mp y.property
    have hy : (⟨firstCoverNormalizationBase j Ω π x,
        mem_closedPoints_iff.mpr hclosed⟩ : closedPoints X) = y := Subtype.ext hx
    have hopen : firstCoverNormalizationBase j Ω π x ∈ Set.range j := by
      rw [hx]
      by_contra hn
      apply hv
      exact (openSourceBoundaryPlaces_finite c j).mem_toFinset.mpr
        ((openSourcePlaceEquiv_mem_boundary_iff c j y).mpr hn)
    have hgroups := firstCoverNormalizationPoint_exists_placeSourceGroups k κ c j x hclosed
    rw [hy] at hgroups
    obtain ⟨R, hR, hD, -⟩ := hgroups
    have : R.IsMaximal := hR
    have hROver : R.LiesOver (IsLocalRing.maximalIdeal
        (openSourcePlaceEquiv c j y).toValuationSubring) :=
      normalizationCommAlgCat_liesOver_maximalIdeal R
    have hRprime : R.IsPrime := Ideal.IsMaximal.isPrime hR
    have localForCurve :=
      @placeAbsoluteArtin_mem_nativeDecomposition
        k F ‹Field k› ‹Finite k› (inferInstanceAs (Field U.functionField))
        (baseToFunctionField (j ≫ c)).toAlgebra
    have localAtInstances :=
      @localForCurve rationalAlgebra rationalTower functionField principalDivisors
    have hlocalInferred :=
      localAtInstances (openSourcePlaceEquiv c j y) R hRprime hROver u
    obtain ⟨d, hd⟩ := hlocalInferred
    have hqd : q d.val ∈ MulAction.stabilizer P x := by
      rw [hD]
      exact ⟨placeFieldSourceDecompositionHom p (openSourcePlaceEquiv c j y) R d, ⟨d, rfl⟩, rfl⟩
    have hvalue := abelianized_marked_equiv_eq_of_conjugate_subgroup
      (arithmeticFirstProjection π).toMonoidHom π'.toMonoidHom
      e.toMulEquiv f.toMulEquiv he hf (MulAction.stabilizer P x)
      (firstCoverInteriorPoint_decomposition_inf_ker_eq_bot
        k κ Ω c j x hclosed hopen) (hconj x hclosed hopen) (q d.val) hqd
    change A (TopologicalAbelianization.map q
        (FunctionField.placeAbsoluteArtin (openSourcePlaceEquiv c j y) u)) =
      B (TopologicalAbelianization.map q
        (FunctionField.placeAbsoluteArtin (openSourcePlaceEquiv c j y) u))
    rw [← hd]
    exact hvalue
  have hresult := abelianized_equiv_eq_of_surjective_precomp q hq e f hsource
  exact hresult

end EtaleFundamentalGroups.Inertia
