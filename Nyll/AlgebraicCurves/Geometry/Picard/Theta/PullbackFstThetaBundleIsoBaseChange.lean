/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PullbackThetaBundleIso
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundleBaseChangeIsoThetaBundleToR

/-! # Theta bundles along a scalar extension -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve BaseChange MonoidalCategory

theorem toR_iso_of_ofR_iso {R : Type u} [CommRing R] {C T : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 (Spec (.of R))) c}
    (A : Type u) [CommRing A] [Algebra R A] {u : T ⟶ Spec (.of A)}
    {N : RigidifiedLineBundle (baseChange R c A) (sectionBaseChange A ε) u}
    {M : RigidifiedLineBundle c ε (u ≫ specMap R A)} (i : N.L ≅ (ofR c ε A M).L) :
    Nonempty ((toR c ε A N).L ≅ M.L) := by
  let E := classesEquiv c ε A u
  have eq : Quotient.mk _ N = E.symm (Quotient.mk _ M) := Quotient.sound ⟨i⟩
  exact Quotient.exact (E.eq_symm_apply.mp eq)

theorem nonempty_pullback_fst_thetaBundle_iso_baseChange
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (M : RigidifiedLineBundle c ε t) (r n : ℕ)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton
        (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (M.L ⊗ sectionTwist c ε t r))).H1 ∧
        Module.finrank k
          (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (M.L ⊗ sectionTwist c ε t r))).H0 = n)
    (R' : Type u) [CommRing R'] [Algebra R R']
    (M' : RigidifiedLineBundle (SmoothProperCurve.baseChange R c R')
      (SmoothProperCurve.sectionBaseChange R' ε)
      (pullback.snd t (Spec.map (CommRingCat.ofHom (algebraMap R R')))))
    (e : M'.L ≅ (BaseChange.ofR c ε R'
      (M.pullbackAlong ⟨pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap R R'))),
        pullback.condition⟩)).L) :
    Nonempty ((Scheme.Modules.pullback
        (pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap R R'))))).obj
        (thetaBundle c ε t M r n) ≅
      thetaBundle (SmoothProperCurve.baseChange R c R') (SmoothProperCurve.sectionBaseChange R' ε)
        (pullback.snd t (Spec.map (CommRingCat.ofHom (algebraMap R R')))) M' r n) := by
  let u := pullback.snd t (specMap R R')
  let f : SchemeHomOver (u ≫ specMap R R') t :=
    ⟨pullback.fst t (specMap R R'), pullback.condition⟩
  obtain ⟨i⟩ := toR_iso_of_ofR_iso R' (N := M') (M := M.pullbackAlong f) e
  obtain ⟨j⟩ := nonempty_thetaBundle_baseChange_iso_thetaBundle_toR R c ε R' u M' r n
  exact (nonempty_pullback_thetaBundle_iso R c ε h𝔉 M r n hfib f (toR c ε R' M') i).map
    (· ≪≫ j.symm)

end AlgebraicGeometry.RelPicard

end
