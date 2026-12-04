module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Models.FunctionFields.CurveRingEquivFunctionField
public import Nyll.AlgebraicCurves.Models.FunctionFields.OpenPairFunctionField
public import Nyll.AlgebraicCurves.Models.Ramification.TameMixedInertiaConstantBoundary
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.TameMixedInertiaCyclicGeometry

/-! # Cyclic inertia stabilizers of the actual finite-stage geometric cover -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Tame

private theorem functionFieldMap_comp_eq_of_square
    {A B C D : Scheme} [IsIntegral A] [IsIntegral B] [IsIntegral C] [IsIntegral D]
    (f : B ⟶ A) (g : C ⟶ A) (r : D ⟶ B) (s : D ⟶ C)
    (hf : DenseRange f) (hg : DenseRange g) (hr : DenseRange r) (hs : DenseRange s)
    (h : r ≫ f = s ≫ g) :
    (r.functionFieldMap hr).comp (f.functionFieldMap hf) =
      (s.functionFieldMap hs).comp (g.functionFieldMap hg) := by
  have eqMap {a b : D ⟶ A} (hab : a = b) (ha : DenseRange a) (hb : DenseRange b) :
      a.functionFieldMap ha = b.functionFieldMap hb := by
    cases hab
    rfl
  exact (functionFieldMap_comp_of_dense f hf r hr).trans
    ((eqMap h _ _).trans (functionFieldMap_comp_of_dense g hg s hs).symm)

/-- The literal geometric Galois cover obtained from a finite constant stage
has cyclic boundary stabilizers. Its original pointed arithmetic subgroup
contains the tame kernel, and the actual scheme pullbacks supply the field
generation and all the scalar towers. -/
theorem finiteStageGeometricStabilizer_isCyclic
    {k E κ : Type} [Field k] [Field E] [Field κ] [IsAlgClosed κ]
    [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
    [Algebra.IsAlgebraic k κ] [Algebra.IsSeparable k κ] [Algebra.IsAlgebraic E κ]
    {C X Cg Xg : Scheme} [IsIntegral C] [IsIntegral X] [IsIntegral Cg] [IsIntegral Xg]
    [IsNormalIntegral X] [IsLocallyNoetherian X]
    [IsNormalIntegral Xg] [IsLocallyNoetherian Xg]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (cg : Cg ⟶ Spec (.of κ)) [IsProper cg] [SmoothOfRelativeDimension 1 cg]
    (j : X ⟶ C) [IsOpenImmersion j] (jg : Xg ⟶ Cg) [IsOpenImmersion jg]
    (W : FiniteEtale X) [IsConnected W] (Y : FiniteEtale Xg) (hY : IsGalois Y)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (z : (fiber xi).obj W)
    (htame : (tameProjection c j xi).toMonoidHom.ker ≤ MulAction.stabilizer π₁ᵉᵗ(xi) z)
    (ce : W.left ⟶ Spec (.of E))
    (he : ce ≫ Spec.algebraMap k E = W.hom ≫ j ≫ c)
    (p : Xg ⟶ X) (q : Y.left ⟶ W.left) (d : Cg ⟶ C) [IsIntegralHom d]
    (hp : DenseRange p) (hq : DenseRange q) (hd : DenseRange d)
    (hbase : IsPullback p (jg ≫ cg) (j ≫ c) (Spec.algebraMap k κ))
    (htop : IsPullback q (Y.hom ≫ jg ≫ cg) ce (Spec.algebraMap E κ))
    (hopen : jg ≫ d = p ≫ j) (hcover : Y.hom ≫ p = q ≫ W.hom)
    (hboundary : ∀ y : Cg, y ∉ Set.range jg → d y ∉ Set.range j) :
    let : IsGalois Y := hY
    let : IsIntegral Y.left := isIntegral_left_of_isConnected_finiteEtale Y
    let g : Y.left ⟶ Xg := Y.hom
    let G := Xg.functionField
    let L := Y.left.functionField
    let : Algebra G L := finiteEtaleFunctionFieldAlgebra Y
    let : FiniteDimensional G L := finiteDimensional_functionField_of_finiteEtale_isConnected Y
    let : _root_.IsGalois G L := isGalois_functionField_of_isGalois_finiteEtale Y hY
    let : Algebra κ G := (baseToFunctionField (jg ≫ cg)).toAlgebra
    let : Algebra κ L := (baseToFunctionField (g ≫ jg ≫ cg)).toAlgebra
    let : IsScalarTower κ G L := IsScalarTower.of_algebraMap_eq (fun a =>
      (Scheme.Hom.functionFieldMap_baseToFunctionField (jg ≫ cg) g
        (finiteEtale_hom_denseRange_of_isConnected Y) a).symm)
    let Ng := literalOpenPairModel cg jg
    let jN : Xg ⟶ Ng.C := jg
    ∀ x : Place.galoisPlacePreimage (L := L) (Ng.openBoundaryPlaces jN),
      IsCyclic (MulAction.stabilizer Gal(L/G) x) := by
  intro galoisCover integralCover g G L geometricAlgebra geometricDegree geometricGalois
    baseAlgebra coverAlgebra scalarTower N jN x
  let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  let f : W.left ⟶ X := W.hom
  let F := X.functionField
  let B := W.left.functionField
  let : Algebra F B := finiteEtaleFunctionFieldAlgebra W
  let : Algebra F G := (p.functionFieldMap hp).toAlgebra
  let : Algebra B L := (q.functionFieldMap hq).toAlgebra
  let : Algebra F L := ((algebraMap B L).comp (algebraMap F B)).toAlgebra
  let : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
  let : Algebra E B := (baseToFunctionField ce).toAlgebra
  let : Algebra k B := ((algebraMap E B).comp (algebraMap k E)).toAlgebra
  let : Algebra k G := ((algebraMap κ G).comp (algebraMap k κ)).toAlgebra
  let : Algebra k L := ((algebraMap κ L).comp (algebraMap k κ)).toAlgebra
  let : Algebra E L := ((algebraMap κ L).comp (algebraMap E κ)).toAlgebra
  let : IsScalarTower k E B := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower k κ G := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower k κ L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower E κ L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower F B L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower k E L := IsScalarTower.to₁₂₄ k E κ L
  let : IsScalarTower k G L := IsScalarTower.to₁₃₄ k κ G L
  let : IsScalarTower E B L := IsScalarTower.of_algebraMap_eq (fun a =>
    (functionFieldMap_constantPullback_commutes ce q (g ≫ jg ≫ cg) htop hq a).symm)
  let : IsScalarTower k B L := IsScalarTower.to₁₃₄ k E B L
  let : IsScalarTower k F B := IsScalarTower.of_algebraMap_eq (fun a => by
    change baseToFunctionField ce (algebraMap k E a) = f.functionFieldMap
      (finiteEtale_hom_denseRange_of_isConnected W) (baseToFunctionField (j ≫ c) a)
    rw [Scheme.Hom.functionFieldMap_baseToFunctionField, ← he]
    exact (baseToFunctionField_comp_algebraMap ce a).symm)
  let : IsScalarTower k F G := IsScalarTower.of_algebraMap_eq (fun a =>
    (functionFieldMap_constantPullback_commutes (j ≫ c) p (jg ≫ cg) hbase hp a).symm)
  let : IsScalarTower k F L := IsScalarTower.to₁₂₄ k F B L
  let : IsScalarTower F G L := IsScalarTower.of_algebraMap_eq' (by
    exact (functionFieldMap_comp_eq_of_square p f g q hp
      (finiteEtale_hom_denseRange_of_isConnected W)
      (finiteEtale_hom_denseRange_of_isConnected Y) hq hcover).symm)
  have hiFG := (constantPullback_functionField_isIntegral_and_adjoin (j ≫ c) p (jg ≫ cg)
    hbase hp).1
  obtain ⟨hiBL, hgen⟩ := constantPullback_functionField_isIntegral_and_adjoin
    ce q (g ≫ jg ≫ cg) htop hq
  let M := literalOpenPairModel c j
  let jM : X ⟶ M.C := j
  let dM : N.C ⟶ M.C := d
  let : IsIntegralHom dM := inferInstanceAs (IsIntegralHom d)
  let : IsOpenImmersion jM := inferInstanceAs (IsOpenImmersion j)
  let hj := Scheme.Hom.denseRange_of_isOpenImmersion j
  let hjg := Scheme.Hom.denseRange_of_isOpenImmersion jg
  have hM (a : F) : j.functionFieldRingEquivOfIsOpenImmersion (M.ffEquiv a) = a := by
    change j.functionFieldRingEquivOfIsOpenImmersion
      (j.functionFieldRingEquivOfIsOpenImmersion.symm a) = a
    exact j.functionFieldRingEquivOfIsOpenImmersion.apply_symm_apply a
  have hN (a : G) : jg.functionFieldRingEquivOfIsOpenImmersion (N.ffEquiv a) = a := by
    change jg.functionFieldRingEquivOfIsOpenImmersion
      (jg.functionFieldRingEquivOfIsOpenImmersion.symm a) = a
    exact jg.functionFieldRingEquivOfIsOpenImmersion.apply_symm_apply a
  have hfield (a : F) : N.ffEquiv (algebraMap F G a) = dM.functionFieldMap hd (M.ffEquiv a) := by
    apply jg.functionFieldRingEquivOfIsOpenImmersion.injective
    rw [hN]
    change algebraMap F G a = jg.functionFieldMap hjg
      (d.functionFieldMap hd (M.ffEquiv a))
    have h := DFunLike.congr_fun (functionFieldMap_comp_eq_of_square d j jg p hd
      hj hjg hp hopen) (M.ffEquiv a)
    change jg.functionFieldMap hjg (d.functionFieldMap hd (M.ffEquiv a)) =
      p.functionFieldMap hp (j.functionFieldRingEquivOfIsOpenImmersion (M.ffEquiv a)) at h
    rw [hM] at h
    exact h.symm
  have hS (v : Place κ G) (hv : v ∈ N.openBoundaryPlaces jN) :
      v.restrictConstants F (K := k) ∈ M.openBoundaryPlaces jM :=
    M.restrictConstants_mem_openBoundaryPlaces N dM hd hfield jM jN hboundary v hv
  have hcurve : IsCurveOver κ G :=
    isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
      cg N.ffEquiv N.ffEquiv_algebraMap
  exact geometricStabilizer_isCyclic_of_arithmeticTame M jM (literalOpenPairModel_generic c j)
    W (isTame_of_tameProjection_ker_le_stabilizer c j W xi z htame) hgen
    (N.openBoundaryPlaces jN) hS x

end EtaleFundamentalGroups.Tame
