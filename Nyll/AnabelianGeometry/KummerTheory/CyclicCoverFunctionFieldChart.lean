module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GaloisCovers.FunctionField
public import Nyll.SchemeTheory.FunctionFields.OpenChartGenericPoints
public import Nyll.AnabelianGeometry.KummerTheory.RationalCyclicRootCoordinate

/-! # The original function-field chart of a pointed cyclic cover -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups

/-- The original finite cover is connected as soon as its actual source is
identified with a connected scheme. -/
theorem finiteEtale_isConnected_of_leftIso
    {X Y : Scheme} [ConnectedSpace X] [ConnectedSpace Y]
    (W : FiniteEtale X) (J : W.left ≅ Y) :
    IsConnected W := by
  let : ConnectedSpace W.left := J.hom.homeomorph.connectedSpace_iff.mpr inferInstance
  exact isConnected_of_connectedSpace_left W

/-- The function-field coefficient map of the actual connected cover is
computed in the literal open chart by comparing their generic morphisms. -/
theorem presentedOpen_functionFieldChartPoint_coefficients
    {X Y C : Scheme} [IsIntegral X] [IsIntegral Y] [IsIntegral C]
    (p : Y ⟶ X) (hp : DenseRange p)
    {F A : Type} [Field F] [CommRing A] (E : F ≃+* C.functionField)
    (i : Y ⟶ C) [IsOpenImmersion i]
    (g : Spec (.of A) ⟶ Y) (e : A ≃+* F) (a : X.functionField →+* A)
    (hg : g ≫ p = Spec.map (CommRingCat.ofHom a) ≫ X.fromSpecStalk (genericPoint X))
    (hi : g ≫ i = Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ C.functionFieldChartPoint E) :
    let E' := E.trans i.functionFieldRingEquivOfIsOpenImmersion
    E'.symm.toRingHom.comp (p.denseFieldMap hp) = e.toRingHom.comp a := by
  intro E'
  have hchart : g = Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
      Y.functionFieldChartPoint E' := by
    apply (cancel_mono i).mp
    rw [hi, Category.assoc, Scheme.functionFieldChartPoint_comp_openImmersion]
  have hcancel : Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.symm.toRingHom) = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : e.toRingHom.comp e.symm.toRingHom = RingHom.id F := by
      ext z
      exact e.apply_symm_apply z
    rw [h]
    exact Scheme.Spec.map_id _
  have hsquare : Y.functionFieldChartPoint E' ≫ p =
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp a)) ≫
        X.fromSpecStalk (genericPoint X) := by
    calc
      Y.functionFieldChartPoint E' ≫ p =
          (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
            Spec.map (CommRingCat.ofHom e.symm.toRingHom)) ≫
            (Y.functionFieldChartPoint E' ≫ p) := by
        rw [hcancel, Category.id_comp]
      _ = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ g ≫ p := by
        rw [hchart]
        simp only [Category.assoc]
      _ = _ := by
        rw [hg, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hmap : CommRingCat.ofHom
      (E'.symm.toRingHom.comp (p.denseFieldMap hp)) =
      CommRingCat.ofHom (e.toRingHom.comp a) := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk (genericPoint X))).mp
    change Spec.map (CommRingCat.ofHom (p.denseFieldMap hp) ≫
        CommRingCat.ofHom E'.symm.toRingHom) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, Spec_functionFieldMap_fromSpecStalk p hp,
      ← Category.assoc, ← Scheme.functionFieldChartPoint, hsquare]
  exact congrArg CommRingCat.Hom.hom hmap

end EtaleFundamentalGroups

namespace AnabelianGeometry.KummerTheory

open EtaleFundamentalGroups
open scoped RatFunc

/-- For the exact rational cyclic model, the actual covering-field embedding
is the original power map in the actual function-field chart. -/
theorem cyclicCover_functionFieldChart_power
    {k : Type} [Field k] {X C : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsIntegral C]
    (W : FiniteEtale X) [IsConnected W] (n : ℕ+)
    {A : Type} [CommRing A] (E : RatFunc k ≃+* C.functionField)
    (i : W.left ⟶ C) [IsOpenImmersion i] (c : RatFunc k ≃+* X.functionField)
    (g : Spec (.of A) ⟶ W.left) (e : A ≃+* RatFunc k) (a : X.functionField →+* A)
    (hg : g ≫ W.hom = Spec.map (CommRingCat.ofHom a) ≫ X.fromSpecStalk (genericPoint X))
    (hi : g ≫ i = Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ C.functionFieldChartPoint E)
    (ha : ∀ f, e (a f) = ratFuncPowerHom k n n.pos (c.symm f)) :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let E' := E.trans i.functionFieldRingEquivOfIsOpenImmersion
    ∀ f : RatFunc k, E'.symm (algebraMap X.functionField W.left.functionField (c f)) =
      ratFuncPowerHom k n n.pos f := by
  intro integral algebra E' f
  let p : W.left ⟶ X := W.hom
  let hp : DenseRange p := finiteEtale_hom_denseRange_of_isConnected W
  have h := DFunLike.congr_fun (presentedOpen_functionFieldChartPoint_coefficients
    p hp E i g e a hg hi) (c f)
  have : IsDominant p := ⟨hp⟩
  exact h.trans ((ha (c f)).trans (congrArg (ratFuncPowerHom k n n.pos) (c.symm_apply_apply f)))

end AnabelianGeometry.KummerTheory
