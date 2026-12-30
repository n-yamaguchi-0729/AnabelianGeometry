/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.BoundaryFrobeniusPointCount
public import Nyll.AnabelianGeometry.FiniteField.OpenCurves.CompactificationH1FromOpenCurve
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.ProperH1TracePresentation
public import Nyll.EtaleCohomology.Classical.AdicIsomorphism
public import Nyll.EtaleCohomology.Frobenius.ScalarPowerQuotient
public import Nyll.EtaleFundamentalGroups.Cohomology.FrobeniusKernelCharacters
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientActionComparison
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
public import Nyll.AlgebraicCurves.Models.Charts.NotIsAffineProper
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField
public import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Nyll.EtaleCohomology.Frobenius.ScalarPowerRanges

/-!
# The intrinsic boundary trace for the original affine open

The quotient by the Frobenius scalar-power core is identified with the actual
residue quotient. Its first-Frobenius trace counts the original rational
omitted points. The literal geometric curve model and actual base-change
open immersion are constructed internally from the original compactification.

Affineness supplies a nonempty geometric boundary: otherwise the open
immersion would identify the proper positive-dimensional curve with an affine
scheme. No boundary cardinality or nonemptiness is an input to the final
trace formula.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.FiniteEtale
open EtaleCohomology.Classical EtaleFundamentalGroups.Cohomology NeronModelInfra
open EtaleCohomology (finiteFieldFrobeniusRationalEllAdicCohomology
  finiteFieldFrobeniusRationalEllAdicCohomology_eq_inverseArithmetic)

namespace AnabelianGeometry.FiniteField

private theorem nonempty_boundary_of_affine
    {K : Type uGeom} {F : Type uField₁} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme.{uGeom}} [Nonempty X] [IsAffine X]
    (j : X ⟶ M.C) [IsOpenImmersion j] : Nonempty (M.openBoundaryPlaces j) := by
  classical
  by_contra hempty
  have hη : genericPoint M.C ∈ Set.range j :=
    ((genericPoint_spec M.C).mem_open_set_iff j.isOpenEmbedding.isOpen_range).mpr
      ⟨j (Classical.choice (inferInstance : Nonempty X)),
        Set.mem_univ _, Set.mem_range_self _⟩
  have hsurj : Surjective j := by
    constructor
    intro z
    by_cases hz : z = genericPoint M.C
    · rw [hz]
      exact hη
    · have hclosed : IsClosed ({z} : Set M.C) :=
        AlgebraicCurve.isClosed_singleton_of_ne_genericPoint M.toBase z hz
      by_contra hnot
      apply hempty
      refine ⟨⟨M.placeEquiv ⟨z, hclosed⟩, ?_⟩⟩
      change (M.placeEquiv.symm (M.placeEquiv ⟨z, hclosed⟩)).val ∉ Set.range j
      rw [M.placeEquiv.symm_apply_apply]
      exact hnot
  have : IsIso j := (isIso_iff_isOpenImmersion_and_surjective j).mpr
    ⟨inferInstance, hsurj⟩
  have hA : IsAffine M.C := IsAffine.of_isIso (inv j)
  apply AlgebraicCurve.not_isAffine_of_isProper_of_isCurveOver K M.toBase ?_ hA
  let : Algebra K M.C.functionField := (baseToFunctionField M.toBase).toAlgebra
  exact isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one M.toBase
    (RingEquiv.refl _) (fun _ => rfl)

private theorem trace_scalarPowerQuotient_eq_boundary
    {𝕜 V W Z : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [AddCommGroup Z] [Module 𝕜 Z]
    (T : Module.End 𝕜 V) (q : 𝕜) (R : V →ₗ[𝕜] W) (P : Z →ₗ[𝕜] V) (t : 𝕜)
    (hcore : LinearMap.range P = LinearMap.scalarPowerCore T q)
    (hex : LinearMap.range P = LinearMap.ker R) (hR : Function.Surjective R)
    (hboundary : ∃ B : Module.End 𝕜 W, R.comp T = B.comp R ∧ LinearMap.trace 𝕜 W B = t) :
    LinearMap.trace 𝕜 (V ⧸ LinearMap.scalarPowerCore T q)
        (LinearMap.scalarPowerQuotient T q) = t := by
  obtain ⟨B, hB, htrace⟩ := hboundary
  have hker := hcore.symm.trans hex
  let E := (Submodule.quotEquivOfEq _ _ hker).trans (R.quotKerEquivOfSurjective hR)
  have hE (x : V ⧸ LinearMap.scalarPowerCore T q) :
      E (LinearMap.scalarPowerQuotient T q x) = B (E x) := by
    refine Submodule.Quotient.induction_on _ x ?_
    intro v
    change R (T v) = B (R v)
    exact LinearMap.congr_fun hB v
  have hconj : E.conj (LinearMap.scalarPowerQuotient T q) = B := by
    apply LinearMap.ext
    intro z
    change E (LinearMap.scalarPowerQuotient T q (E.symm z)) = B z
    rw [hE, E.apply_symm_apply]
  exact (LinearMap.trace_conj' (LinearMap.scalarPowerQuotient T q) E).symm.trans
    ((congrArg (LinearMap.trace 𝕜 W) hconj).trans htrace)

private theorem boundary_scalarPowerQuotient_trace
    {k K : Type uGeom} {F : Type uField₁} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    [Algebra k K] [Algebra.IsAlgebraic k K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    {C U : Scheme.{uGeom}} (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : U ⟶ C) [IsOpenImmersion i]
    [IsIntegral (pullback (specMap k K) (i ≫ c))]
    [IsAffine (pullback (specMap k K) (i ≫ c))]
    (M : CurveModel K F) (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase)
    (j : pullback (specMap k K) (i ≫ c) ⟶ M.C) [IsOpenImmersion j]
    (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k K) =
      pullback.snd (specMap k K) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k K) (i ≫ c))
    {Ω : Type uGeom} [Field Ω] [Algebra (pullback (specMap k K) (i ≫ c)).functionField Ω]
    [IsSepClosed Ω] [IsSepClosure (pullback (specMap k K) (i ≫ c)).functionField Ω]
    (p : ℕ+) [Fact (p : ℕ).Prime] (hp : IsUnit ((p : ℕ) : K)) :
    let X := pullback (specMap k K) (i ≫ c)
    let θU := coefficientBaseChangeIso k K (i ≫ c)
      (FiniteField.frobeniusAlgEquivOfAlgebraic k K)
    let T := rationalEllAdicCohomologyPullback (p : ℕ) θU.inv 1
    LinearMap.trace ℚ_[p]
        (rationalEllAdicCohomology (p : ℕ) X 1 ⧸
          LinearMap.scalarPowerCore T (Fintype.card k : ℚ_[p]))
        (LinearMap.scalarPowerQuotient T (Fintype.card k : ℚ_[p])) =
      (Fintype.card k : ℚ_[p]) *
        ((Nat.card {y : SchemeHomOver (𝟙 (Spec (.of k))) c //
          y.val (IsLocalRing.closedPoint k) ∉ Set.range i} : ℚ_[p]) - 1) := by
  intro X θU T
  let geom := X.genericExtensionMorphism Ω
  let : Fintype (M.openBoundaryPlaces j) := (M.openBoundaryPlaces_finite j).fintype
  have : Nonempty (M.openBoundaryPlaces j) := nonempty_boundary_of_affine M j
  let R := rationalEllAdicBoundaryMap M j hj geom (p : ℕ) hp
  exact trace_scalarPowerQuotient_eq_boundary T (Fintype.card k : ℚ_[p]) R
    (rationalEllAdicCohomologyPullback (p : ℕ) j 1) _
    (properH1_range_eq_scalarPowerCore c i M eC heC j hj hproj hbase (Ω := Ω) p hp)
    (range_rationalEllAdicPullback_eq_ker_boundaryMap M j hj geom (p : ℕ) hp)
    (rationalEllAdicBoundaryMap_surjective M j hj geom (p : ℕ) hp)
    (exists_boundaryFrobenius_rationalPoint_trace c i M eC heC j hj hproj hbase
      (Ω := Ω) (p : ℕ) hp)

private theorem trace_scalarPowerQuotient_eq_of_pullback_iso
    {X Y : Scheme.{uGeom}} (s : X ≅ Y) (a : X ⟶ X) (b : Y ⟶ Y)
    (h : a ≫ s.hom = s.hom ≫ b) (ℓ : ℕ) [Fact ℓ.Prime]
    (G : Module.End ℚ_[ℓ] (rationalEllAdicCohomology ℓ Y 1))
    (hG : G = rationalEllAdicCohomologyPullback ℓ b 1) (q t : ℚ_[ℓ])
    (htrace : LinearMap.trace ℚ_[ℓ]
        (rationalEllAdicCohomology ℓ X 1 ⧸
          LinearMap.scalarPowerCore (rationalEllAdicCohomologyPullback ℓ a 1) q)
        (LinearMap.scalarPowerQuotient (rationalEllAdicCohomologyPullback ℓ a 1) q) = t) :
    LinearMap.trace ℚ_[ℓ]
        (rationalEllAdicCohomology ℓ Y 1 ⧸ LinearMap.scalarPowerCore G q)
        (LinearMap.scalarPowerQuotient G q) = t := by
  let E := rationalEllAdicCohomologyIso ℓ s.symm 1
  have hE := rationalEllAdicPullback_iso_intertwines s a b h ℓ G hG
  exact (LinearMap.trace_scalarPowerQuotient_eq_of_equivariant
    (rationalEllAdicCohomologyPullback ℓ a 1) G E hE q).symm.trans htrace

private def boundaryTraceAt
    (k K : Type uGeom) [Field k] [Fintype k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    {U : Scheme.{uGeom}} (f : U ⟶ Spec (.of k)) (p : ℕ+) [Fact (p : ℕ).Prime] : ℚ_[p] :=
  let _overU : U.Over (Spec (.of k)) := ⟨f⟩
  let Frob := finiteFieldFrobeniusRationalEllAdicCohomology k K U (p : ℕ) 1
  LinearMap.trace ℚ_[p]
    (rationalEllAdicCohomology (p : ℕ) (pullback f (specMap k K)) 1 ⧸
      LinearMap.scalarPowerCore Frob (Fintype.card k : ℚ_[p]))
    (LinearMap.scalarPowerQuotient Frob (Fintype.card k : ℚ_[p]))

private theorem boundary_trace_presentation
    {k K : Type uGeom} {F : Type uField₁} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    [Algebra k K] [Algebra.IsAlgebraic k K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    {C U : Scheme.{uGeom}} (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : U ⟶ C) [IsOpenImmersion i]
    [IsIntegral (pullback (specMap k K) (i ≫ c))]
    [IsAffine (pullback (specMap k K) (i ≫ c))]
    (M : CurveModel K F) (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase)
    (j : pullback (specMap k K) (i ≫ c) ⟶ M.C) [IsOpenImmersion j]
    (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k K) =
      pullback.snd (specMap k K) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k K) (i ≫ c))
    {Ω : Type uGeom} [Field Ω] [Algebra (pullback (specMap k K) (i ≫ c)).functionField Ω]
    [IsSepClosed Ω] [IsSepClosure (pullback (specMap k K) (i ≫ c)).functionField Ω]
    (p : ℕ+) [Fact (p : ℕ).Prime] (hp : IsUnit ((p : ℕ) : K)) :
    boundaryTraceAt k K (i ≫ c) p =
      (Fintype.card k : ℚ_[p]) *
        ((Nat.card {y : SchemeHomOver (𝟙 (Spec (.of k))) c //
          y.val (IsLocalRing.closedPoint k) ∉ Set.range i} : ℚ_[p]) - 1) := by
  let f := i ≫ c
  let _overU : U.Over (Spec (.of k)) := ⟨f⟩
  let b := specMap k K
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k K
  let θ := coefficientBaseChangeIso k K f σ
  let τ : pullback f b ⟶ pullback f b := Scheme.constantFieldTwist k K U σ.symm
  exact trace_scalarPowerQuotient_eq_of_pullback_iso (pullbackSymmetry b f) θ.inv τ
    (coefficientBaseChangeIso_inv_pullbackSymmetry k K U σ) (p : ℕ)
    (finiteFieldFrobeniusRationalEllAdicCohomology k K U (p : ℕ) 1)
    (finiteFieldFrobeniusRationalEllAdicCohomology_eq_inverseArithmetic k K U (p : ℕ) 1)
    (Fintype.card k : ℚ_[p]) _
    (boundary_scalarPowerQuotient_trace c i M eC heC j hj hproj hbase (Ω := Ω) p hp)

/-- For the original affine open, first-Frobenius trace on the intrinsic
H¹ quotient counts the original rational omitted points. The actual geometric
model, finite nonempty boundary, residue map and Frobenius comparison are
constructed from the original compactification. -/
theorem affineOpen_boundaryScalarPowerTrace
    (k L : Type uGeom) [Field k] [Fintype k] [Field L] [IsAlgClosed L]
    [Algebra k L] [Algebra.IsAlgebraic k L]
    {U C : Scheme.{uGeom}} [U.Over (Spec (.of k))] [C.Over (Spec (.of k))] [IsAffine U]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [GeometricallyIntegral (C ↘ Spec (.of k))]
    [ConnectedSpace ↑(pullback (specMap k L) (U ↘ Spec (.of k)))]
    (i : U ⟶ C) [IsOpenImmersion i]
    (hi : i ≫ (C ↘ Spec (.of k)) = (U ↘ Spec (.of k)))
    (p : ℕ+) [Fact (p : ℕ).Prime] (hp : IsUnit ((p : ℕ) : L)) :
    let Frob := finiteFieldFrobeniusRationalEllAdicCohomology k L U (p : ℕ) 1
    LinearMap.trace ℚ_[p]
        (rationalEllAdicCohomology (p : ℕ)
          (pullback (U ↘ Spec (.of k)) (specMap k L)) 1 ⧸
          LinearMap.scalarPowerCore Frob (Fintype.card k : ℚ_[p]))
        (LinearMap.scalarPowerQuotient Frob (Fintype.card k : ℚ_[p])) =
      (Fintype.card k : ℚ_[p]) *
        ((Nat.card {y : SchemeHomOver (𝟙 (Spec (.of k))) (C ↘ Spec (.of k)) //
          y.val (IsLocalRing.closedPoint k) ∉ Set.range i} : ℚ_[p]) - 1) := by
  intro Frob
  let c := C ↘ Spec (.of k)
  let fU := i ≫ c
  let b := specMap k L
  have : ConnectedSpace ↑(pullback b fU) :=
    Eq.mp (congrArg (fun (f : U ⟶ Spec (.of k)) => ConnectedSpace ↑(pullback b f)) hi.symm)
      (inferInstance : ConnectedSpace ↑(pullback b (U ↘ Spec (.of k))))
  let fL : pullback fU b ⟶ pullback c b :=
    pullback.lift (pullback.fst fU b ≫ i) (pullback.snd fU b)
      (by rw [Category.assoc]; exact pullback.condition)
  have hfst : fL ≫ pullback.fst c b = pullback.fst fU b ≫ i := pullback.lift_fst _ _ _
  have hsnd : fL ≫ pullback.snd c b = pullback.snd fU b := pullback.lift_snd _ _ _
  have hpull : IsPullback (fL ≫ pullback.snd c b) (pullback.fst fU b) b (i ≫ c) := by
    rw [hsnd]
    exact (IsPullback.of_hasPullback fU b).flip
  have hsmall : IsPullback fL (pullback.fst fU b) (pullback.fst c b) i :=
    hpull.of_right hfst (IsPullback.of_hasPullback c b).flip
  have : IsOpenImmersion fL := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (show MorphismProperty Scheme from IsOpenImmersion)) hsmall.flip
    (inferInstance : IsOpenImmersion i)
  have : SmoothOfRelativeDimension 1 fU := smoothOfRelativeDimension_comp 0 1 i c
  have : Smooth fU := SmoothOfRelativeDimension.smooth 1 fU
  let X := pullback b fU
  let Y := pullback c b
  let cL := baseChange k c L
  have : IsIntegral X := isIntegral_of_smooth_of_preconnectedSpace (pullback.fst b fU)
  have : IsAffine X := isAffine_of_isAffineHom (pullback.snd b fU)
  have : IsIntegral Y := isIntegral_pullback_Spec_field b
  let s : X ≅ pullback fU b := pullbackSymmetry b fU
  let F := Y.functionField
  let : Algebra L F := (baseToFunctionField cL).toAlgebra
  have : IsCurveOver L F := isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one cL
    (RingEquiv.refl _) (fun _ => rfl)
  have : Algebra.EssFiniteType L F := essFiniteType_functionField cL
  let M : CurveModel L F := CurveModel.ofSmoothProperCurve cL
  let eC : M.C ≅ pullback c b := Iso.refl Y
  have heC : eC.hom ≫ pullback.snd c b = M.toBase := Category.id_comp _
  let j : X ⟶ M.C := s.hom ≫ fL
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (s.hom ≫ fL))
  have hj : DenseRange j := j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j
  have hproj : j ≫ eC.hom ≫ pullback.fst c b = pullback.snd b fU ≫ i := by
    change (s.hom ≫ fL) ≫ (𝟙 Y) ≫ pullback.fst c b = _
    rw [Category.id_comp, Category.assoc, hfst, ← Category.assoc,
      pullbackSymmetry_hom_comp_fst]
  have hbase : j ≫ M.toBase = pullback.fst b fU := by
    change (s.hom ≫ fL) ≫ pullback.snd c b = _
    rw [Category.assoc, hsnd, pullbackSymmetry_hom_comp_snd]
  let Ω := SeparableClosure X.functionField
  have htrace := boundary_trace_presentation (k := k) (K := L) (F := F) (C := C) (U := U)
    c i M eC heC j hj hproj hbase (Ω := Ω) p hp
  exact (congrArg (fun f => boundaryTraceAt k L f p) hi.symm).trans htrace

end AnabelianGeometry.FiniteField
