/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Descent.GlueOfCocycle
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.SchemeTheory.Modules.Descent.UnitCocycleTrivializations
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection

public import Nyll.SchemeTheory.Modules.IsoAppEqISupEqTop

/-! # Pulling transition functions back -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open GlueOfCocycle

private theorem pullTransition {X Y : Scheme.{u}} (g : Y ⟶ X) {L : X.Modules}
    {U V : X.Opens} (s : Γ(L, U)) (t : Γ(L, V)) (a : Γ(X, U ⊓ V))
    (h : L.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op t =
      a • L.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s) :
    g.app (U ⊓ V) a • ((pullback g).obj L).presheaf.map
      (homOfLE (g.preimage_mono inf_le_left : g ⁻¹ᵁ (U ⊓ V) ≤ g ⁻¹ᵁ U)).op
        (pullbackLocalSection g s) =
    ((pullback g).obj L).presheaf.map
      (homOfLE (g.preimage_mono inf_le_right : g ⁻¹ᵁ (U ⊓ V) ≤ g ⁻¹ᵁ V)).op
        (pullbackLocalSection g t) := by
  have left := map_homOfLE_pullbackLocalSection g (inf_le_left : U ⊓ V ≤ U) s
  have right := map_homOfLE_pullbackLocalSection g (inf_le_right : U ⊓ V ≤ V) t
  exact (congrArg (fun x => g.app (U ⊓ V) a • x) left).trans
    ((pullbackLocalSection_smul g a _).symm.trans
      ((congrArg (fun x : Γ(L, U ⊓ V) => pullbackLocalSection g x) h.symm).trans right.symm))

theorem exists_pullback_glueOfCocycle_iso
    {X X' : Scheme.{u}} (g : X' ⟶ X) {ι : Type u} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤)
    (c : Scheme.Modules.UnitCocycle U) :
    ∃ φ : (Scheme.Modules.pullback g).obj (Scheme.Modules.glueOfCocycle c) ≅
      Scheme.Modules.glueOfCocycle (c.comap g),
      ∀ i, φ.hom.app (g ⁻¹ᵁ U i) (Scheme.Modules.pullbackLocalSection g (Scheme.Modules.glueFrame c
        i)) =
        Scheme.Modules.glueFrame (c.comap g) i := by
  refine exists_iso_of_cover_transitions (fun _ _ => True) (fun _ _ => Or.inl trivial)
    (fun i => g ⁻¹ᵁ U i) (g.iSup_preimage_eq_top hU)
    (fun i => pullbackLocalSection g (glueFrame c i)) (glueFrame (c.comap g))
    (fun i => (isFrameOn_glueFrame c i).pullbackLocalSection g)
    (isFrameOn_glueFrame (c.comap g)) ?_
  intro i j _
  exact ⟨(c.comap g).u i j, pullTransition g _ _ _ (map_glueFrame_eq_smul c i j),
    (map_glueFrame_eq_smul (c.comap g) i j).symm⟩

end AlgebraicGeometry.Scheme.Modules
