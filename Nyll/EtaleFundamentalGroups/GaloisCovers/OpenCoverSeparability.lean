/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverDegree
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FunctionField
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictAlongSurjective
public import Mathlib.FieldTheory.Separable

/-!
# Separability of actual compactified etale cover maps

The two original open-immersion function-field equivalences transport the proved finite
etale function-field separability. Compatibility follows from the actual commuting square
and generic-point naturality.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The original compactification field map is separable because its actual open
restriction is finite etale. No characteristic-zero assumption is needed. -/
theorem separableAlong_openCover_of_actual_square
    {K F E : Type} [Field K] [IsAlgClosed K]
    [Field F] [Field E] [Algebra K F] [Algebra K E]
    (M : CurveModel K F) (N : CurveModel K E)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (W : FiniteEtale X) [IsConnected W]
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hsurj : Function.Surjective d)
    (k : W.left ⟶ N.C) [IsOpenImmersion k]
    (hsquare : k ≫ d = W.hom ≫ j) :
    SeparableAlong K (M.finiteCurveFieldMap N d hd hsurj) := by
  have hIntegral : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  have hsep : Algebra.IsSeparable X.functionField W.left.functionField :=
    isSeparable_functionField_of_finiteEtale_isConnected W
  have : IsIntegral ((Functor.id Scheme).obj W.left) := hIntegral
  have : IsIntegral ((Functor.fromPUnit X).obj W.right) :=
    inferInstanceAs (IsIntegral X)
  let hj : DenseRange j :=
    j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j
  let hk : DenseRange k :=
    k.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace k
  let hw : DenseRange W.hom := finiteEtale_hom_denseRange_of_isConnected W
  let φ := M.finiteCurveFieldMap N d hd hsurj
  let : Algebra F E := algebraAlong φ
  have hcomp :
      (k.functionFieldMap hk).comp (d.functionFieldMap hsurj.denseRange) =
        (W.hom.functionFieldMap hw).comp (j.functionFieldMap hj) := by
    rw [functionFieldMap_comp_of_dense d hsurj.denseRange k hk,
      functionFieldMap_comp_of_dense (X := M.C) (Y := X) (Z := W.left) j hj W.hom hw]
    congr 1
  change Algebra.IsSeparable F E
  refine (Algebra.IsSeparable.iff_of_equiv_equiv
    (M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion)
    (N.ffEquiv.trans k.functionFieldRingEquivOfIsOpenImmersion) ?_).mpr hsep
  ext a
  change W.hom.functionFieldMap hw (j.functionFieldMap hj (M.ffEquiv a)) =
    k.functionFieldMap hk (N.ffEquiv (φ a))
  rw [finiteCurveFieldMap_eq_actual_functionFieldMap M N d hd hsurj a]
  exact (DFunLike.congr_fun hcomp (M.ffEquiv a)).symm

/-- A connected finite etale open cover still has nonempty actual boundary in
arbitrary characteristic. Separability is supplied by the original open square. -/
theorem openBoundary_nonempty_of_finiteEtale_square
    {K F E : Type} [Field K] [IsAlgClosed K]
    [Field F] [Field E] [Algebra K F] [Algebra K E]
    (M : CurveModel K F) (N : CurveModel K E)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (W : FiniteEtale X) [IsConnected W]
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hsurj : Function.Surjective d)
    (k : W.left ⟶ N.C) [IsOpenImmersion k]
    (hsquare : k ≫ d = W.hom ≫ j)
    (hboundary : ∀ y : N.C, y ∉ Set.range k ↔ d y ∉ Set.range j)
    (hS : (M.openBoundaryPlaces j).Nonempty) :
    (N.openBoundaryPlaces k).Nonempty := by
  let φ := M.finiteCurveFieldMap N d hd hsurj
  let hφ := M.finiteCurveFieldMap_integral N d hd hsurj
  have hfin := M.finiteCurveFieldMap_finite N d hd hsurj
  have hsep := separableAlong_openCover_of_actual_square M N j W d hd hsurj k hsquare
  obtain ⟨v, hv⟩ := hS
  obtain ⟨w, hw⟩ := Place.restrictAlong_surjective φ hφ hfin hsep v
  refine ⟨w, ?_⟩
  rw [M.openBoundaryPlaces_eq_restrict_preimage N d hd hsurj j k hboundary]
  change w.restrictAlong φ hφ ∈ M.openBoundaryPlaces j
  change w.restrictAlong φ hφ = v at hw
  rw [hw]
  exact hv

end EtaleFundamentalGroups
