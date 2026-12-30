/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundaryNonempty
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The literal geometric model of an open smooth proper curve

The model uses the actual proper constant extension and its actual function
field. Its open map is the existing coefficient base-change map followed by
the actual pullback symmetry. A point of the original boundary lifts to this
same model and gives an omitted place. No geometric comparison or boundary
existence is assumed beyond the original compactification and boundary.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits AlgebraicCurve
open AlgebraicCurves.Models.Proofs.IsCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral CurveModel.smooth

/-- The original proper constant extension, its function field, and the
literal coefficient extension of the open immersion supply all model maps
and an actual omitted place. The displayed projections keep the same open
and proper constant extensions. -/
theorem exists_geometricOpenCurveModel
    (k K : Type u) [Field k] [Field K] [PerfectField K] [Algebra k K]
    {C U : Scheme.{u}} (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : U ⟶ C) [IsOpenImmersion i] [Nonempty U]
    (hboundary : ((Set.range i)ᶜ).Nonempty) :
    let b := Spec.algebraMap k K
    let CK := pullback c b
    let cK : CK ⟶ Spec (.of K) := pullback.snd c b
    let _ : IsIntegral CK :=
      GeometricallyIntegral.isIntegral_of_subsingleton cK
    let _ : Algebra K CK.functionField := (baseToFunctionField cK).toAlgebra
    Algebra.EssFiniteType K CK.functionField ∧ IsCurveOver K CK.functionField ∧
      ∃ (M : CurveModel K CK.functionField) (e : M.C ≅ CK)
        (jK : pullback b (i ≫ c) ⟶ M.C),
        IsOpenImmersion jK ∧ DenseRange jK ∧
          e.hom ≫ pullback.snd c b = M.toBase ∧
          jK ≫ e.hom ≫ pullback.fst c b = pullback.snd b (i ≫ c) ≫ i ∧
          jK ≫ M.toBase = pullback.fst b (i ≫ c) ∧
          (M.openBoundaryPlaces jK).Nonempty := by
  intro b CK cK integralCK alg
  have hft : Algebra.EssFiniteType K CK.functionField :=
    (SmoothModelFunctionField.stageA cK).1
  have hcurve : IsCurveOver K CK.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one cK
      (RingEquiv.refl _) (fun _ => rfl)
  let M : CurveModel K CK.functionField := CurveModel.ofSmoothProperCurve cK
  let e : M.C ≅ CK := Iso.refl CK
  let q : pullback b (i ≫ c) ⟶ CK :=
    coefficientModelMap b c i ≫ (pullbackSymmetry b c).hom
  let jK : pullback b (i ≫ c) ⟶ M.C := q
  have hcoeff : IsOpenImmersion (coefficientModelMap b c i) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (coefficientBaseChange_isPullback b c i).flip inferInstance
  have hopen : IsOpenImmersion jK := by
    change IsOpenImmersion q
    dsimp only [q]
    infer_instance
  have hdense : DenseRange jK :=
    jK.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace jK
  have hproj : jK ≫ pullback.fst c b = pullback.snd b (i ≫ c) ≫ i := by
    change q ≫ pullback.fst c b = pullback.snd b (i ≫ c) ≫ i
    dsimp only [q]
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullback.lift_snd _ _ _
  have hbase : jK ≫ M.toBase = pullback.fst b (i ≫ c) := by
    change (coefficientModelMap b c i ≫ (pullbackSymmetry b c).hom) ≫
      pullback.snd c b = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact pullback.lift_fst _ _ _
  have : Surjective b := by
    constructor
    intro z
    exact ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩
  have hboundaryK : ((Set.range jK)ᶜ).Nonempty := by
    obtain ⟨x, hx⟩ := hboundary
    obtain ⟨y, hy⟩ := (pullback.fst c b).surjective x
    refine ⟨y, ?_⟩
    rintro ⟨z, hz⟩
    apply hx
    refine ⟨pullback.snd b (i ≫ c) z, ?_⟩
    have hsquare := congrArg (fun m : pullback b (i ≫ c) ⟶ C => m z) hproj
    change pullback.fst c b (jK z) = i (pullback.snd b (i ≫ c) z) at hsquare
    exact hsquare.symm.trans ((congrArg (pullback.fst c b) hz).trans hy)
  refine ⟨hft, hcurve, M, e, jK, hopen, hdense, ?_, ?_, hbase, ?_⟩
  · exact Category.id_comp cK
  · change q ≫ (𝟙 CK) ≫ pullback.fst c b = pullback.snd b (i ≫ c) ≫ i
    rw [Category.id_comp]
    exact hproj
  · exact (M.openBoundaryPlaces_nonempty_iff_complement_nonempty jK).mpr hboundaryK

end EtaleFundamentalGroups
