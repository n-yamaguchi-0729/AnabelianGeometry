/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroup
import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponent

/-! # Actual Galois covers over intermediate finite étale schemes

The graph of the intermediate map exhibits its source as a connected
subobject of the pullback of the original Galois cover.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry

namespace AlgebraicGeometry.FiniteEtale

/-- A connected finite étale Galois cover is Galois over every connected
intermediate finite étale scheme. -/
theorem isGalois_over_intermediate
    {S : Scheme.{u}} [ConnectedSpace S]
    (A B : FiniteEtale S) [IsGalois A] [ConnectedSpace B.left]
    (f : A ⟶ B) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ A.left) :
    IsGalois (C := FiniteEtale B.left) (FiniteEtale.mk f.left) := by
  have : ConnectedSpace A.left := connectedSpace_left_of_isConnected A
  let W : FiniteEtale B.left := FiniteEtale.mk f.left
  have : ConnectedSpace W.left := inferInstanceAs (ConnectedSpace A.left)
  have : IsConnected W := isConnected_of_connectedSpace_left W
  let geomIntermediate : Spec (.of Ω) ⟶ B.left := geom ≫ f.left
  let p := Limits.pullback.fst A.hom B.hom
  have square : 𝟙 A.left ≫ A.hom = f.left ≫ B.hom :=
    (Category.id_comp _).trans (MorphismProperty.Over.w f).symm
  let graph : W ⟶ (pullback B.hom).obj A := MorphismProperty.Over.homMk
    (Limits.pullback.lift (𝟙 A.left) f.left square)
    (Limits.pullback.lift_snd (𝟙 A.left) f.left square)
  have section_eq : graph.left ≫ p = 𝟙 A.left :=
    Limits.pullback.lift_fst (𝟙 A.left) f.left square
  have : Mono graph := by
    constructor
    intro C a b h
    apply MorphismProperty.Over.Hom.ext
    have eq := congrArg (fun k : C ⟶ (pullback B.hom).obj A => k.left ≫ p) h
    change (a.left ≫ graph.left) ≫ p = (b.left ≫ graph.left) ≫ p at eq
    erw [Category.assoc, Category.assoc, section_eq, Category.comp_id, Category.comp_id] at eq
    exact eq
  let z := (fiberObjEquivHom geomIntermediate W).symm (Over.homMk geom rfl)
  exact isGalois_of_mono_pullback (X := B.left) (Y := S) B.hom geomIntermediate A W graph z

end AlgebraicGeometry.FiniteEtale
