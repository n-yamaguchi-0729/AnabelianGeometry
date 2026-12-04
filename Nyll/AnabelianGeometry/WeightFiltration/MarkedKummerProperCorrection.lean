/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.OpenCurveCohomologyExactness
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1PullbackComposition

/-! # Correcting the lifted residue vector by an original proper H¹ class -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory TopologicalSpace
open EtaleFundamentalGroups.Cohomology

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- A matched residue vector from the relative punctured family can be corrected
to any prescribed class on the geometric closed fibre. The proper correction
uses the actual cohomology pullback along the compactified fibre morphism. -/
theorem exists_relativeKummerClass_lift_of_matchedResidues
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    (M : CurveModel K F) (n : ℕ+) (hn : IsUnit ((n : ℕ) : K))
    {X U T : Scheme} [IsIntegral X] [IsNormalIntegral X] [CompactSpace X]
    [ConnectedSpace U] [ConnectedSpace T]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (basePoint : Spec (.of Ω) ⟶ X)
    (g : X ⟶ U) (q : U ⟶ T) (z : M.C ⟶ T) (hSq : g ≫ q = j ≫ z)
    (A : AddCommGrpCat) [Finite A]
    (e : A ≅ AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K)))
    (hp : Function.Surjective (constantCohomologyPullback z A 1)) :
    let lift := (Sheaf.H.map ((constantSheaf X.smallEtaleTopology AddCommGrpCat).map e.hom) 1).comp
      (constantCohomologyPullback g A 1)
    ∀ (a : Sheaf.H ((constantSheaf U.smallEtaleTopology AddCommGrpCat).obj A) 1)
      (b : FiniteKummerH1 K X n),
      finiteResidue M n j hj hn basePoint b = finiteResidue M n j hj hn basePoint (lift a) →
      ∃ a' : Sheaf.H ((constantSheaf U.smallEtaleTopology AddCommGrpCat).obj A) 1, lift a' = b := by
  intro lift a b heq
  let C := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K))
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have : NeZero ((n : ℕ) : K) := ⟨hn.ne_zero⟩
  have : Finite C := inferInstance
  let d := b - lift a
  have hzero : finiteResidue M n j hj hn basePoint d = 0 := by
    change finiteResidue M n j hj hn basePoint (b - lift a) = 0
    rw [map_sub, heq, sub_self]
  have hproper := (finiteResidue_eq_zero_iff_pullback M n j hj hn basePoint d).mp hzero
  obtain ⟨w, hw⟩ := hproper
  let A_C := constantSheaf M.C.smallEtaleTopology AddCommGrpCat
  let wA := Sheaf.H.map (A_C.map e.inv) 1 w
  have hwA : Sheaf.H.map (A_C.map e.hom) 1 wA = w := by
    let E := A_C.mapIso e
    change Sheaf.H.map E.hom 1 (Sheaf.H.map E.inv 1 w) = w
    rw [← Sheaf.H.map_comp_apply, E.inv_hom_id, Sheaf.H.map_id_apply]
  obtain ⟨w₀, hw₀⟩ := hp wA
  let a₀ := constantCohomologyPullback q A 1 w₀
  have hBase : constantCohomologyPullback g A 1 a₀ = constantCohomologyPullback j A 1 wA := by
    have h₁ := (constantFiniteH1Pullback_comp g q basePoint A w₀).symm
    have h₂ := (constantFiniteH1Pullback_comp j z basePoint A w₀).symm
    have h₃ := congrArg (fun p : X ⟶ T ↦ constantCohomologyPullback p A 1 w₀) hSq
    have h₄ := congrArg (constantCohomologyPullback j A 1) hw₀
    exact h₁.trans (h₃.trans (h₂.symm.trans h₄))
  have hCorr : lift a₀ = d := by
    let H := Sheaf.H.map ((constantSheaf X.smallEtaleTopology AddCommGrpCat).map e.hom) 1
    have h₁ := congrArg H hBase
    have h₂ := constantCohomologyPullback_naturality j A C e.hom 1 wA
    have h₃ := congrArg (constantCohomologyPullback j C 1) hwA
    exact h₁.trans (h₂.trans (h₃.trans hw))
  refine ⟨a + a₀, ?_⟩
  rw [map_add, hCorr]
  exact (add_comm _ _).trans (sub_add_cancel b (lift a))

end AnabelianGeometry.WeightFiltration
