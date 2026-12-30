/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Descent.GlueOfCocycle
public import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
public import Nyll.SchemeTheory.Modules.IsoAppEqISupEqTop
public import Nyll.SchemeTheory.Modules.Tensor.TensorFrames
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality

/-! # Coordinates and change of frame

Compute each transition by applying the inverse coordinate equivalence.
The common-transition criterion compares the glued line directly with
the original module, the structure sheaf and a tensor product.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

open GlueOfCocycle

theorem exists_unitCocycle_map_eq_smul_of_isFrameOn
    {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens}
    {M : X.Modules} (e : ∀ i, Γ(M, U i)) (he : ∀ i, IsFrameOn (e i) (U i)) :
    ∃ c : UnitCocycle U, ∀ i j,
      M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (e j) =
        c.u i j • M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (e i) := by
  let v (i : ι) {W : X.Opens} (a : W ≤ U i) := M.presheaf.map (homOfLE a).op (e i)
  let t (i j : ι) : Γ(X, U i ⊓ U j) :=
    ((he i).parametrization (W := U i ⊓ U j) inf_le_left inf_le_left).symm (v j inf_le_right)
  have acts (i j : ι) : t i j • v i (inf_le_left : U i ⊓ U j ≤ U i) = v j inf_le_right :=
    ((he i).parametrization (W := U i ⊓ U j) inf_le_left inf_le_left).apply_symm_apply _
  have onOpen (i j : ι) {W : X.Opens} (a : W ≤ U i) (b : W ≤ U j) :
      rO (le_inf a b) (t i j) • v i a = v j b := by
    have eq := congrArg (M.presheaf.map (homOfLE (le_inf a b)).op) (acts i j)
    dsimp only [v] at eq
    rw [M.map_smul] at eq
    simp only [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp] at eq
    exact eq
  refine ⟨⟨t, ?_, ?_⟩, fun i j => (acts i j).symm⟩
  · intro i
    exact ((he i).bijective (W := U i ⊓ U i) inf_le_left inf_le_left).injective
      ((acts i i).trans (one_smul _ _).symm)
  · intro i j k
    let W := U i ⊓ U j ⊓ U k
    have a : W ≤ U i := inf_le_left.trans inf_le_left
    have b : W ≤ U j := inf_le_left.trans inf_le_right
    have d : W ≤ U k := inf_le_right
    apply ((he i).bijective a a).injective
    change (rO (le_inf a b) (t i j) * rO (le_inf b d) (t j k)) • v i a =
      rO (le_inf a d) (t i k) • v i a
    rw [mul_smul, smul_comm, onOpen i j a b, onOpen j k b d, onOpen i k a d]

theorem exists_iso_glueOfCocycle_app_eq_glueFrame
    {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) (c :
      UnitCocycle U)
    {M : X.Modules} (e : ∀ i, Γ(M, U i)) (he : ∀ i, IsFrameOn (e i) (U i))
    (htrans : ∀ i j, M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (e j) =
      c.u i j • M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (e i)) :
    ∃ φ : M ≅ glueOfCocycle c, ∀ i, φ.hom.app (U i) (e i) = glueFrame
      c i := by
  exact exists_iso_of_cover_transitions (fun _ _ => True) (fun _ _ => Or.inl trivial)
    U hU e (glueFrame c) he (isFrameOn_glueFrame c)
    (fun i j _ => ⟨c.u i j, (htrans i j).symm, (map_glueFrame_eq_smul c i j).symm⟩)

theorem exists_glueOfCocycle_trivial_iso_tensorUnit
    {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) :
    ∃ φ : glueOfCocycle (UnitCocycle.trivial U) ≅ 𝟙_ X.Modules,
      ∀ i, φ.hom.app (U i) (glueFrame (UnitCocycle.trivial U) i) =
        unitSection (U i) := by
  let c := UnitCocycle.trivial U
  refine exists_iso_of_cover_transitions (fun _ _ => True) (fun _ _ => Or.inl trivial)
    U hU (glueFrame c) (fun i => unitSection (U i)) (isFrameOn_glueFrame c)
      (fun i => isFrameOn_unitSection (U i)) ?_
  intro i j _
  refine ⟨1, (map_glueFrame_eq_smul c i j).symm, ?_⟩
  rw [one_smul, map_unitSection, map_unitSection]

theorem exists_glueOfCocycle_mul_iso_tensor
    {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) (c c' :
      UnitCocycle U) :
    ∃ φ : glueOfCocycle (c.mul c') ≅ glueOfCocycle c ⊗
      glueOfCocycle c',
      ∀ i, φ.hom.app (U i) (glueFrame (c.mul c') i) =
        tensorSections (glueFrame c i) (glueFrame c'
          i) := by
  refine exists_iso_of_cover_transitions (fun _ _ => True) (fun _ _ => Or.inl trivial)
    U hU (glueFrame (c.mul c')) (fun i => tensorSections (glueFrame c i) (glueFrame c' i))
    (isFrameOn_glueFrame (c.mul c'))
    (fun i => (isFrameOn_glueFrame c i).tensorSections (isFrameOn_glueFrame c' i)) ?_
  intro i j _
  refine ⟨c.u i j * c'.u i j, (map_glueFrame_eq_smul (c.mul c') i j).symm, ?_⟩
  rw [map_tensorSections, map_tensorSections, map_glueFrame_eq_smul c i j,
    map_glueFrame_eq_smul c' i j, tensorSections_smul_pair]

end AlgebraicGeometry.Scheme.Modules
