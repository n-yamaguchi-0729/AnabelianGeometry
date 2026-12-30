/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.RelativeTamePGroupCompactification

/-!
# The actual relative primary cover extends over the intermediate proper curve

The actual relative finite model and its exact boundary are constructed by
the existing perfect-field compactification theorem. Total tameness and the
relative p-group deck group make that same map etale. The original relative
cover is its categorical pullback, by the exact boundary equality.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicCurve

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

local instance relativeExtensionCoverFiniteEtale {X : Scheme} (W : FiniteEtale X) :
    IsFiniteEtale W.hom := W.prop

/-- An actual relative primary Galois cover in a total tame tower comes from
a finite etale cover of the original intermediate compactification. -/
theorem exists_relative_proper_extension_of_total_isTame
    {K F E : Type} [Field K] [IsAlgClosed K]
    [Field F] [Field E] [Algebra K F] [Algebra K E]
    (M : CurveModel K F) (N : CurveModel K E)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (B : FiniteEtale X) [IsConnected B]
    [IsIntegral B.left] [IsNormalIntegral B.left] [IsLocallyNoetherian B.left]
    (R : FiniteEtale B.left) [IsGalois R]
    (htame : Tame.IsTame M.toBase j (FiniteEtale.mk (R.hom ≫ B.hom)))
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hdSurj : Function.Surjective d)
    (k : B.left ⟶ N.C) [IsOpenImmersion k] [QuasiCompact k] [QuasiSeparated k]
    (hk : k ≫ d = B.hom ≫ j)
    (hkBoundary : ∀ y : N.C, y ∉ Set.range k ↔ d y ∉ Set.range j)
    (p : ℕ) [Fact p.Prime] [CharP K p] (hP : IsPGroup p (Aut R)) :
    ∃ V : FiniteEtale N.C, Nonempty ((FiniteEtale.pullback k).obj V ≅ R) := by
  have hIntegral : IsIntegral R.left := isIntegral_left_of_isConnected_finiteEtale R
  let cR : R.left ⟶ Spec (.of K) := R.hom ≫ k ≫ N.toBase
  let : Algebra K R.left.functionField := (baseToFunctionField cR).toAlgebra
  have : IsIntegral ((Functor.id Scheme).obj R.left) := hIntegral
  have : IsIntegral ((Functor.fromPUnit B.left).obj R.right) :=
    inferInstanceAs (IsIntegral B.left)
  obtain ⟨P, e, l, he, heFinite, hlOpen, hl, hlBoundary⟩ :=
    exists_open_cover_curveModel_square_boundary_of_perfectField N k R
  have : IsFinite e := heFinite
  have : IsOpenImmersion l := hlOpen
  have : Surjective R.hom := IsFiniteEtale.surjective R.hom
  have heSurj : Function.Surjective e :=
    surjective_finite_extension_of_open_square k R.hom R.hom.surjective l e hl
  have : Etale e := relative_compactification_etale_of_total_isTame M N P j B R htame
    d hd hdSurj e he heSurj k hk hkBoundary l hl hlBoundary p hP
  have : IsFiniteEtale e := ⟨⟩
  have hrange : e ⁻¹ᵁ k.opensRange = l.opensRange := by
    ext y
    change e y ∈ Set.range k ↔ y ∈ Set.range l
    constructor
    · intro hy
      by_contra hnot
      exact (hlBoundary y).mp hnot hy
    · intro hy
      by_contra hnot
      exact (hlBoundary y).mpr hnot hy
  have H : IsPullback R.hom l k e :=
    IsOpenImmersion.isPullback R.hom l k e hl hrange
  let i : R.left ≅ pullback e k := H.flip.isoPullback
  have hi : i.hom ≫ pullback.snd e k = R.hom := H.flip.isoPullback_hom_snd
  let V : FiniteEtale N.C := FiniteEtale.mk e
  exact ⟨V, ⟨MorphismProperty.Over.isoMk i.symm ((Iso.inv_comp_eq i).mpr hi.symm)⟩⟩

end EtaleFundamentalGroups
