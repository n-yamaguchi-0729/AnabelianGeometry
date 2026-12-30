/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.InvertibleThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Picard.PushforwardPullbackIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Determinants.PullbackDetIsoDetPullback
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.PullbackSectionTwistIso
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicBaseChange

/-! # Base change for the dual determinant of the twisted Picard bundle -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open MonoidalCategory

theorem pullback_dualDet_of_comparison {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    {E : Y.Modules} {F : X.Modules} (rank : Scheme.Modules.IsLocallyFreeOfRank n E)
    (e : (Scheme.Modules.pullback f).obj E ≅ F) :
    Nonempty ((Scheme.Modules.pullback f).obj (Scheme.Modules.tensorDual (Scheme.Modules.det n E)) ≅
      Scheme.Modules.tensorDual (Scheme.Modules.det n F)) := by
  have inv := Scheme.Modules.isInvertible_det_of_isLocallyFreeOfRank rank
  obtain ⟨p⟩ := Scheme.Modules.nonempty_pullback_det_iso_det_pullback f n rank
  let i := p ≪≫ (Scheme.Modules.sheafifiedExteriorPower X n).mapIso e
  exact (Scheme.Modules.IsInvertible.pullback_dual f inv).map fun j =>
    j ≪≫ Scheme.Modules.dualMapIso i

theorem nonempty_pullback_thetaBundle_iso
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec
      (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
      [LocallyOfFiniteType t]
    (M : RigidifiedLineBundle c ε t) (r n : ℕ)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (M.L ⊗ sectionTwist c ε t
        r))).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (M.L ⊗ sectionTwist c
          ε t r))).H0 = n)
    (ψ : SchemeHomOver t' t) (M' : RigidifiedLineBundle c ε t') (e : M'.L ≅ (M.pullbackAlong ψ).L) :
    Nonempty ((Scheme.Modules.pullback ψ.val).obj (thetaBundle c ε t M r n) ≅ thetaBundle c ε t'
      M' r n) := by
  refine pullback_dualDet_of_comparison ψ.val
    (locallyFree_twistedPicardBundle R c ε h𝔉 M r n hfib) ?_
  let b := ( nonempty_pushforward_pullback_iso_of_forall_fibre R c ε h𝔉 ψ _
    (M.isInvertible.tensor (invertible_marked_twist ε t r)) n hfib).some
  let a := (nonempty_pullback_sectionTwist_iso R c ε ψ r).some
  exact b.symm ≪≫ (Scheme.Modules.pushforward (pullback.snd c t')).mapIso
    (Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ (e.symm ⊗ᵢ a))

end AlgebraicGeometry.RelPicard

end
