/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverH1BaseChange
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.SchemeTheory.Modules.Tensor.PullbackTensorUnitObjIsoHomAppPullbackLocalSectionUnitSection
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal

/-! # Pulling back a pair of frames with a specified transition function -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

theorem HomOver.exists_isFrameOn_pullback_of_map_eq_smul
    {R : Type u} [CommRing R] {S : Type u} [CommRing S] {τ : R →+* S}
    {X : Scheme.{u}} {𝒱 : X.TwoAffineOpenCover} {c : X ⟶ Spec (.of R)}
    {Y : Scheme.{u}} {𝒲 : Y.TwoAffineOpenCover} {c' : Y ⟶ Spec (.of S)}
    (f : HomOver τ 𝒱 c 𝒲 c') (M : X.Modules)
    (s₀ : Γ(M, 𝒱.U0)) (s₁ : Γ(M, 𝒱.U1))
    (hs₀ : Scheme.Modules.IsFrameOn s₀ 𝒱.U0) (hs₁ : Scheme.Modules.IsFrameOn s₁ 𝒱.U1)
    (t : Γ(X, 𝒱.U0 ⊓ 𝒱.U1))
    (ht : M.presheaf.map (homOfLE inf_le_right).op s₁ = t • M.presheaf.map (homOfLE inf_le_left).op
      s₀) :
    ∃ (s₀' : Γ((Scheme.Modules.pullback f.hom).obj M, 𝒲.U0))
      (s₁' : Γ((Scheme.Modules.pullback f.hom).obj M, 𝒲.U1)),
      Scheme.Modules.IsFrameOn s₀' 𝒲.U0 ∧ Scheme.Modules.IsFrameOn s₁' 𝒲.U1 ∧
      ((Scheme.Modules.pullback f.hom).obj M).presheaf.map (homOfLE inf_le_right).op s₁' =
        (show Γ(Y, 𝒲.U0 ⊓ 𝒲.U1) from f.map01 t) •
        ((Scheme.Modules.pullback f.hom).obj M).presheaf.map (homOfLE inf_le_left).op s₀' := by
  let P := (Scheme.Modules.pullback f.hom).obj M
  refine ⟨_, _, ((hs₀.pullbackLocalSection f.hom).map (homOfLE f.U0_le)).mono f.U0_le,
    ((hs₁.pullbackLocalSection f.hom).map (homOfLE f.U1_le)).mono f.U1_le, ?_⟩
  have eq := congrArg (fun x : Γ(M, 𝒱.U0 ⊓ 𝒱.U1) =>
    P.presheaf.map (homOfLE f.inf_le).op (Scheme.Modules.pullbackLocalSection f.hom x)) ht
  rw [Scheme.Modules.pullbackLocalSection_smul, Scheme.Modules.map_smul,
    ← Scheme.Modules.map_homOfLE_pullbackLocalSection,
    ← Scheme.Modules.map_homOfLE_pullbackLocalSection] at eq
  have compose {U V W : Y.Opens} (i : V ≤ U) (j : W ≤ V) (x : Γ(P, U)) :
      P.presheaf.map (homOfLE j).op (P.presheaf.map (homOfLE i).op x) =
        P.presheaf.map (homOfLE (j.trans i)).op x :=
    (PresheafOfModules.map_comp_apply P.val (homOfLE i).op (homOfLE j).op x).symm
  rw [compose, compose] at eq ⊢
  exact eq

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
