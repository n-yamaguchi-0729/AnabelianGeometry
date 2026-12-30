/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ext
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Norm.NormModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.Norm.NormFrameTransition
public import Nyll.SchemeTheory.Modules.Frames.IsoAppEqIsFrameOn
public import Nyll.SchemeTheory.Modules.Tensor.TensorFrames
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import Nyll.SchemeTheory.Modules.Functoriality.LocallyFreePushforwardFinite
public import Nyll.SchemeTheory.Modules.Frames.LocallyFreeBasis
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.InvertibleNorm
public import Nyll.SchemeTheory.Modules.IsoAppEqISupEqTop
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality

/-! # Scalar transitions of the norm of an inverse image -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open NormTransition

variable {X Y : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
  (d : ℕ) (hd : ∀ y : Y, π.finrank y = d)

include hd

private theorem normChartAt {L : Y.Modules} (line : IsInvertible L) (y : Y) :
    ∃ (U : Y.Opens) (s : Γ(L, U)) (c : Chart π d ((pullback π).obj L) U),
      y ∈ U ∧ IsFrameOn s U ∧ c.s = pullbackLocalSection π s ∧ IsFrameOn c.sectionOn U := by
  obtain ⟨V, t, hv, ht⟩ := line.exists_isFrameOn y
  obtain ⟨B, hb, e, basis⟩ := ((IsInvertible.unit X).rank_pushforward π d hd).exists_basis y
  let U := V ⊓ B
  let s := L.presheaf.map (homOfLE (inf_le_left : U ≤ V)).op t
  have hs : IsFrameOn s U := (ht.map (homOfLE inf_le_left)).mono inf_le_left
  let r := homOfLE (inf_le_right : U ≤ B)
  let f := fun k => (E π).presheaf.map r.op (e k)
  obtain ⟨c, eq, frame⟩ := normChart π d ((pullback π).obj L) U f (by
    intro W i
    obtain ⟨b, spec⟩ := basis W (i.trans inf_le_right)
    refine ⟨b, fun k => ?_⟩
    rw [spec]
    change _ = ((E π).presheaf.map r.op ≫ (E π).presheaf.map (homOfLE i).op) (e k)
    rw [← Functor.map_comp]
    rfl) (pullbackLocalSection π s)
        (hs.pullbackLocalSection π)
  exact ⟨U, s, c, ⟨hv, hb⟩, hs, eq, frame⟩

theorem nonempty_normModule_pullback_iso_tensorPow {L : Y.Modules} (hL : IsInvertible L) :
    Nonempty (normModule π d ((pullback π).obj L) ≅ L.tensorPow d) := by
  choose U s c data using normChartAt π d hd hL
  have cover : ⨆ y, U y = ⊤ :=
    top_unique fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y, (data y).1⟩
  obtain ⟨iso, _⟩ := exists_iso_of_cover_transitions (fun _ _ : Y => True)
    (fun _ _ => Or.inl trivial) U cover (fun i => (c i).sectionOn)
    (fun i => tensorPowSection (s i) d) (fun i => (data i).2.2.2)
    (fun i => (data i).2.1.tensorPowSection d) (by
      intro i j _
      let W := U i ⊓ U j
      obtain ⟨g, hg, _⟩ := (data i).2.1.existsUnique (inf_le_left : W ≤ U i) inf_le_left
        (L.presheaf.map (homOfLE (inf_le_right : W ≤ U j)).op (s j))
      refine ⟨g ^ d, ?_, ?_⟩
      · have trans := (c i).transition (c j) (inf_le_left : W ≤ U i) inf_le_right (π.app W g) (by
          rw [Chart.generator, Chart.generator, (data j).2.2.1, (data i).2.2.1,
            map_homOfLE_pullbackLocalSection, map_homOfLE_pullbackLocalSection,
            ← pullbackLocalSection_smul, hg]
          exact inf_le_left)
        let : Algebra Γ(Y, W) Γ(X, π ⁻¹ᵁ W) := (π.app W).hom.toAlgebra
        obtain ⟨b, _⟩ := (c i).basis W inf_le_left
        let B : Module.Basis (Fin d) Γ(Y, W) Γ(X, π ⁻¹ᵁ W) := b
        have scalar : Algebra.norm Γ(Y, W) (π.app W g) = g ^ d := by
          simpa only [Fintype.card_fin] using! Algebra.norm_algebraMap_of_basis B g
        dsimp only at trans
        erw [scalar] at trans
        exact trans.symm
      · rw [map_tensorPowSection, map_tensorPowSection, ← tensorPowSection_smul, hg])
  exact ⟨iso⟩

end AlgebraicGeometry.Scheme.Modules
