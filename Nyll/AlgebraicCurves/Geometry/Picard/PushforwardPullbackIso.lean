/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.IsIsoBaseChangeHomPushforward
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle

/-! Comparison of pullback and pushforward. -/

open Stacks.AlgebraicGeometry.AffinePushforward (baseChangeNatTrans)

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

namespace JacobianVarieties.Picard.Proofs
namespace Nonempty_pushforward_pullback_iso_of_forall_fibre.PFBCSketch

export AlgebraicGeometry.RelPicard (isPullback_baseChangeSnd)
export JacobianVarieties.Picard.Proofs.IsIso_baseChangeHom_pushforward_of_forall_fibre.PFBCSketch
  (fromSpec_comp_eq_specMap)

end Nonempty_pushforward_pullback_iso_of_forall_fibre.PFBCSketch
end JacobianVarieties.Picard.Proofs

namespace AlgebraicGeometry.RelPicard

theorem nonempty_pushforward_pullback_iso_of_forall_fibre
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec
      (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
      [LocallyOfFiniteType t]
    (ψ : SchemeHomOver t' t) (F : (pullback c t).Modules) (hF : Scheme.Modules.IsInvertible F)
      (n : ℕ)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 = n) :
    Nonempty ((Scheme.Modules.pushforward (pullback.snd c t')).obj ((Scheme.Modules.pullback
      (baseChangeSnd c ψ)).obj F) ≅
      (Scheme.Modules.pullback ψ.val).obj ((Scheme.Modules.pushforward (pullback.snd c t)).obj F))
        := by
  have := isIso_baseChangeHom_pushforward_of_forall_fibre R c ε h𝔉 ψ F hF n hfib
  exact ⟨(asIso ((baseChangeNatTrans (isPullback_baseChangeSnd c ψ).w).app F)).symm⟩

end AlgebraicGeometry.RelPicard
