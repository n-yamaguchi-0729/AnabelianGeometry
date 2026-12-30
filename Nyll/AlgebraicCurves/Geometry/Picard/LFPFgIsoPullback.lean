/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.IsLFPInjRelPicardPresheaf
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackIsoInvertible

/-! # Descending a rigidified bundle by normalizing after descent

Start over the image of the coefficient ring. This works even if the coefficient
map has a kernel. The two cartesian comparison squares identify the pullback
of a descended module with the original module before rigidification.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace AlgebraicGeometry.RelPicard.LFP

open Scheme.TwoAffineOpenCover

theorem exists_fg_nonempty_iso_pullbackAlong
    (R : Type u) [CommRing R] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover) (c : C ⟶ Spec
        (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (A : Type u) [CommRing A] [Algebra R A] (M : RigidifiedLineBundle c ε
        (Scheme.TwoAffineOpenCover.specMap R A)) :
    ∃ (A₀ : Subalgebra R A) (_ : A₀.FG) (M₀ : RigidifiedLineBundle c ε
        (Scheme.TwoAffineOpenCover.specMap R A₀)),
      Nonempty ((M₀.pullbackAlong (RelPicard.LFP.stageHom R A₀.val)).L ≅ M.L) := by
  let i : FGSubalgebra R A := ⟨⊥, Subalgebra.fg_bot⟩
  let p := pullback.snd c (specMap R ↥i.val)
  obtain ⟨hc, hs⟩ := qcqs ↥i.val (𝒱.pullback c ↥i.val) p
  let topSquare := isPullback_baseChangeSnd c (stageHom R i.val.val)
  let α := topSquare.isoPullback
  obtain ⟨j, hij, L, hL, desc⟩ :=
    Scheme.Modules.exists_isInvertible_nonempty_pullback_iso_of_isInvertible_of_isDirectLimit
      (transition R A) (inclusionAt R A) (stagesExhaust R A) i p
      ((Scheme.Modules.pullback α.inv).obj M.L) (M.isInvertible.pullback α.inv)
  let inc := stageHom R (Subalgebra.inclusion (show i.val ≤ j.val from hij))
  let stageSquare := isPullback_baseChangeSnd c inc
  let β := stageSquare.isoPullback
  let ψ := stageHom R j.val.val
  let f := baseChangeSnd c ψ
  let δ := α.inv ≫ f ≫ β.hom
  have tri : f ≫ baseChangeSnd c inc = baseChangeSnd c (stageHom R i.val.val) := by
    dsimp only [f]
    rw [baseChangeSnd_comp]
    apply congrArg (baseChangeSnd c)
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom (inclusionAt R A j)) ≫
      Spec.map (CommRingCat.ofHom (transition R A i j hij)) =
      Spec.map (CommRingCat.ofHom (inclusionAt R A i))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  obtain ⟨e⟩ := desc δ (by
    dsimp only [δ, α, β]
    erw [Category.assoc, Category.assoc, stageSquare.isoPullback_hom_fst, tri,
      topSquare.isoPullback_inv_fst]
    rfl) (by
    dsimp only [δ, α, β, f]
    erw [Category.assoc, Category.assoc, stageSquare.isoPullback_hom_snd,
      (isPullback_baseChangeSnd c ψ).w,
      ← Category.assoc, topSquare.isoPullback_inv_snd]; rfl)
  let N := (Scheme.Modules.pullback β.hom).obj L
  have hN : Scheme.Modules.IsInvertible N := hL.pullback _
  have square : f ≫ β.hom = α.hom ≫ δ := by
    dsimp only [δ]
    rw [Iso.hom_inv_id_assoc]
  let lifted : (Scheme.Modules.pullback f).obj N ≅ M.L :=
    Stacks.Cech.pullbackSquareIso δ β.hom α.hom f square L ≪≫
    (Scheme.Modules.pullback α.hom).mapIso e ≪≫
    (Scheme.Modules.pullbackComp _ _).app M.L ≪≫
    (Scheme.Modules.pullbackCongr α.hom_inv_id).app M.L ≪≫
    (Scheme.Modules.pullbackId _).app M.L
  refine ⟨j.val, j.property, RigidifiedLineBundle.ofInvertible (ε := ε) N hN, ?_⟩
  obtain ⟨e₁⟩ := RigidifiedLineBundle.nonempty_ofInvertible_pullbackAlong_iso (ε := ε) ψ hN
  obtain ⟨e₂⟩ := RigidifiedLineBundle.nonempty_ofInvertible_iso_of_iso (ε := ε)
    (hN.pullback f) M.isInvertible lifted
  exact ⟨e₁ ≪≫ e₂ ≪≫ (RigidifiedLineBundle.nonempty_ofInvertible_iso_of_rigidified M).some⟩

end AlgebraicGeometry.RelPicard.LFP
