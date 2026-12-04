/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverSeparability
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FunctionFieldAutomorphisms

/-!
# The actual Galois field extension of an original compactified cover

The existing open-square field comparison transports the native Galois function-field
theorem. The same comparison proves composition for the original compactification field
maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The original compactification field map is Galois because its actual open
restriction is the original Galois finite etale cover. -/
theorem isGalois_openCover_of_actual_square
    {K F E : Type} [Field K] [IsAlgClosed K]
    [Field F] [Field E] [Algebra K F] [Algebra K E]
    (M : CurveModel K F) (N : CurveModel K E)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (W : FiniteEtale X) [IsGalois W]
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hsurj : Function.Surjective d)
    (k : W.left ⟶ N.C) [IsOpenImmersion k]
    (hsquare : k ≫ d = W.hom ≫ j) :
    let _ : Algebra F E := algebraAlong (M.finiteCurveFieldMap N d hd hsurj)
    _root_.IsGalois F E := by
  intro alg
  have hIntegral : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  have : _root_.IsGalois X.functionField W.left.functionField :=
    isGalois_functionField_of_isGalois_finiteEtale W inferInstance
  have : IsIntegral ((Functor.id Scheme).obj W.left) := hIntegral
  have : IsIntegral ((Functor.fromPUnit X).obj W.right) :=
    inferInstanceAs (IsIntegral X)
  let hj : DenseRange j :=
    j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j
  let hk : DenseRange k :=
    k.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace k
  let hw : DenseRange W.hom := finiteEtale_hom_denseRange_of_isConnected W
  let φ := M.finiteCurveFieldMap N d hd hsurj
  have hcomp :
      (k.functionFieldMap hk).comp (d.functionFieldMap hsurj.denseRange) =
        (W.hom.functionFieldMap hw).comp (j.functionFieldMap hj) := by
    rw [functionFieldMap_comp_of_dense d hsurj.denseRange k hk,
      functionFieldMap_comp_of_dense (X := M.C) (Y := X) (Z := W.left) j hj W.hom hw]
    congr 1
  let eF := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
  let eE := N.ffEquiv.trans k.functionFieldRingEquivOfIsOpenImmersion
  have hforward : (algebraMap X.functionField W.left.functionField).comp eF.toRingHom =
      eE.toRingHom.comp (algebraMap F E) := by
    ext a
    change W.hom.functionFieldMap hw (j.functionFieldMap hj (M.ffEquiv a)) =
      k.functionFieldMap hk (N.ffEquiv (φ a))
    rw [finiteCurveFieldMap_eq_actual_functionFieldMap M N d hd hsurj a]
    exact (DFunLike.congr_fun hcomp (M.ffEquiv a)).symm
  apply _root_.IsGalois.of_equiv_equiv (f := eF.symm) (g := eE.symm)
  ext a
  apply eE.injective
  have h := DFunLike.congr_fun hforward (eF.symm a)
  change algebraMap X.functionField W.left.functionField (eF (eF.symm a)) =
    eE (algebraMap F E (eF.symm a)) at h
  change eE (algebraMap F E (eF.symm a)) =
    eE (eE.symm (algebraMap X.functionField W.left.functionField a))
  simpa only [eF.apply_symm_apply, eE.apply_symm_apply] using h.symm

/-- The field map of the original composite finite curve map is the
composite of the two original field maps. -/
theorem finiteCurveFieldMap_comp
    {K F E L : Type} [Field K] [IsAlgClosed K]
    [Field F] [Field E] [Field L] [Algebra K F] [Algebra K E] [Algebra K L]
    (M : CurveModel K F) (N : CurveModel K E) (P : CurveModel K L)
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase) [IsFinite d]
    (hdSurj : Function.Surjective d)
    (e : P.C ⟶ N.C) (he : e ≫ N.toBase = P.toBase) [IsFinite e]
    (heSurj : Function.Surjective e)
    (hcomp : (e ≫ d) ≫ M.toBase = P.toBase) :
    M.finiteCurveFieldMap P (e ≫ d) hcomp (hdSurj.comp heSurj) =
      (N.finiteCurveFieldMap P e he heSurj).comp
        (M.finiteCurveFieldMap N d hd hdSurj) := by
  ext a
  apply P.ffEquiv.injective
  change P.ffEquiv (M.finiteCurveFieldMap P (e ≫ d) hcomp (hdSurj.comp heSurj) a) =
    P.ffEquiv (N.finiteCurveFieldMap P e he heSurj (M.finiteCurveFieldMap N d hd hdSurj a))
  calc
    _ = (e ≫ d).functionFieldMap (hdSurj.comp heSurj).denseRange (M.ffEquiv a) :=
      finiteCurveFieldMap_eq_actual_functionFieldMap M P (e ≫ d)
        hcomp (hdSurj.comp heSurj) a
    _ = e.functionFieldMap heSurj.denseRange
        (d.functionFieldMap hdSurj.denseRange (M.ffEquiv a)) :=
      (DFunLike.congr_fun
        (functionFieldMap_comp_of_dense d hdSurj.denseRange e heSurj.denseRange)
          (M.ffEquiv a)).symm
    _ = e.functionFieldMap heSurj.denseRange
        (N.ffEquiv (M.finiteCurveFieldMap N d hd hdSurj a)) :=
      congrArg (e.functionFieldMap heSurj.denseRange)
        (finiteCurveFieldMap_eq_actual_functionFieldMap M N d hd hdSurj a).symm
    _ = _ := (finiteCurveFieldMap_eq_actual_functionFieldMap N P e he heSurj
      (M.finiteCurveFieldMap N d hd hdSurj a)).symm


end EtaleFundamentalGroups
