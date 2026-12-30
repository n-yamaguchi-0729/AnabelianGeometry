/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIsoPointDifferenceModule
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundleTensorPointsSubBasepointTensorFoldrPullbackIso

/-! # The theta square from one translation factor -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open MonoidalCategory AlgebraicCurve GoodReductionJacobian SmoothProperCurve

private def thetaSquare {T : Scheme.{u}} {Y X Y' X' Q : T.Modules}
    (i : Y' ⊗ Q ≅ Y) (j : X' ⊗ Q ≅ X) : Y ⊗ X' ≅ Y' ⊗ X :=
  (i.symm ⊗ᵢ Iso.refl _) ≪≫ α_ _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ ((β_ _ _) ≪≫ j))

theorem nonempty_thetaBundle_tensor_pullbackAlong_tensor_iso_of_fibrewiseAlgEquivZero
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (g : ℕ)
    (hg : ∀ (k' : Type u) [Field k'] [IsAlgClosed k'] (s : Spec (CommRingCat.of k') ⟶ Spec
      (CommRingCat.of k))
      (L : Type u) [Field L] [Algebra k' L] (M : CurveModel k' L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k' L) (g' : ℕ),
      (∀ D : Divisor k' L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType t]
    (M : RigidifiedLineBundle c ε t) (hM : FibrewiseAlgEquivZero M)
    (N₁ N₂ : RigidifiedLineBundle c ε (𝟙 (Spec (CommRingCat.of k))))
    (hN₁ : FibrewiseAlgEquivZero N₁) (hN₂ : FibrewiseAlgEquivZero N₂)
    (r : ℕ) (hr : 2 * g ≤ r + 1) :
    Nonempty (
      thetaBundle c ε t (M.tensor (N₁.pullbackAlong ⟨t, Category.comp_id t⟩)) r (r + 1 - g) ⊗
        thetaBundle c ε t (M.tensor (N₂.pullbackAlong ⟨t, Category.comp_id t⟩)) r (r + 1 - g) ≅
      thetaBundle c ε t (M.tensor ((N₁.tensor N₂).pullbackAlong ⟨t, Category.comp_id t⟩)) r (r + 1
        - g) ⊗
        thetaBundle c ε t M r (r + 1 - g)) := by
  let f : SchemeHomOver t (𝟙 _) := ⟨t, Category.comp_id t⟩
  let B := M.tensor (N₁.pullbackAlong f)
  have zero := hN₂.overField.pullback (toProdSpec c) (pullback.lift_snd _ _ _)
  obtain ⟨P, ⟨rep⟩⟩ := zero.exists_iso_pointsSubBasepointModule ε h𝔉
    (N₂.isInvertible.pullback (toProdSpec c))
  let i := (fstPullbackToProdSpecPullbackIso c N₂.L).symm ≪≫ rep
  obtain ⟨bottom⟩ := nonempty_thetaBundle_tensor_pointsSubBasepoint_tensor_foldr_pullback_iso
    k c ε h𝔉 g hg M hM P N₂ hN₂ i r hr
  obtain ⟨top⟩ := nonempty_thetaBundle_tensor_pointsSubBasepoint_tensor_foldr_pullback_iso
    k c ε h𝔉 g hg B (hM.tensor (hN₁.pullback f)) P N₂ hN₂ i r hr
  let j : (M.tensor ((N₁.tensor N₂).pullbackAlong f)).L ≅ (B.tensor (N₂.pullbackAlong f)).L :=
    (Iso.refl M.L ⊗ᵢ (RigidifiedLineBundle.nonempty_tensor_pullbackAlong_iso f N₁ N₂).some) ≪≫
      (α_ _ _ _).symm
  obtain ⟨translate⟩ := nonempty_thetaBundle_iso_of_iso c ε t
    (M.tensor ((N₁.tensor N₂).pullbackAlong f)) (B.tensor (N₂.pullbackAlong f)) j r (r + 1 - g)
  obtain ⟨factor⟩ := ThetaEvaluation.compare M N₁ P
  exact ⟨thetaSquare ((translate ⊗ᵢ factor.symm) ≪≫ top) bottom⟩

end AlgebraicGeometry.RelPicard

end
