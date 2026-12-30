/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.BaseChange
public import Nyll.SchemeTheory.Modules.Functoriality.BaseChangeHom
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.IsIsoBaseChangeHomPushforward
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataBaseChange
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicBaseChange

/-! Nonvanishing of the pulled-back counit. -/

open Stacks.AlgebraicGeometry.AffinePushforward (baseChangeNatTrans)

public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

namespace AlgebraicGeometry.RelPicard

/-- A surjective comparison and a nonzero section rule out zero evaluation.
Take the mate of evaluation before testing the resulting epimorphism. -/
private theorem evaluation_nonzero {X Y T S : Scheme.{u}}
    {f : X ⟶ T} {p : Y ⟶ S} {g : Y ⟶ X} {u : S ⟶ T}
    (sq : g ≫ f = p ≫ u) (M : X.Modules)
    [Epi ((baseChangeNatTrans sq).app M)]
    [Nontrivial Γ((Scheme.Modules.pullback g).obj M, ⊤)] :
    (Scheme.Modules.pullback g).map
      ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app M) ≠ 0 := by
  intro zero
  let N := (Scheme.Modules.pullback g).obj M
  let A := (Scheme.Modules.pullback u).obj ((Scheme.Modules.pushforward f).obj M)
  let B := (Scheme.Modules.pushforward p).obj N
  let e := (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv A N
  have mate : e.symm ((baseChangeNatTrans sq).app M) = 0 := by
    unfold e
    rw [Adjunction.homEquiv_counit, Scheme.Modules.baseChangeHom_counit,
      zero, comp_zero]
  have van : (baseChangeNatTrans sq).app M = 0 := by
    rw [← e.apply_symm_apply ((baseChangeNatTrans sq).app M), mate]
    unfold e
    rw [Adjunction.homEquiv_unit]
    have push : (Scheme.Modules.pushforward p).map
        (0 : (Scheme.Modules.pullback p).obj A ⟶ N) = 0 := by
      apply Scheme.Modules.hom_ext
      intro U
      ext x
      rfl
    rw [push, comp_zero]
  have idzero : 𝟙 B = 0 := by
    apply (cancel_epi ((baseChangeNatTrans sq).app M)).mp
    erw [Category.comp_id, van, comp_zero]
  obtain ⟨v, hv⟩ := exists_ne (0 : Γ(N, ⊤))
  exact hv (congrArg (fun w : B ⟶ B => Scheme.Modules.Hom.app w ⊤
    (show Γ(B, ⊤) from v)) idzero)

theorem pullback_map_counit_app_ne_zero_of_forall_fibre_of_twoAffineOpenCover
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [Flat c] (𝒱 : C.TwoAffineOpenCover)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (M : (pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H0 = 1)
    {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ T) :
    (Scheme.Modules.pullback (mapOnProdOver c x rfl)).map
      ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd c t)).counit.app M) ≠ 0 := by
  let ψ : SchemeHomOver (x ≫ t) t := ⟨x, rfl⟩
  let p := pullback.snd c (x ≫ t)
  let g := baseChangeSnd c ψ
  let N := (Scheme.Modules.pullback g).obj M
  let : Algebra R k := (Spec.preimage (x ≫ t)).hom.toAlgebra
  have h : Scheme.TwoAffineOpenCover.specMap R k = x ≫ t :=
    Spec.map_preimage (x ≫ t)
  let V : (pullback c (x ≫ t)).TwoAffineOpenCover := h ▸ 𝒱.pullback c k
  obtain ⟨W, ⟨compare⟩, _⟩ := exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback
    c t M x p g (isPullback_mapOnProdOver c x rfl) N (Iso.refl _) V
  have : Nontrivial (W.sectionsOf (fibreAt c t x) (fibreModule c t x M)).H0 :=
    Module.nontrivial_of_finrank_eq_succ (hfib k x W).2
  obtain ⟨sections, _⟩ := V.exists_linearEquiv_sectionsOf_H0 p N
  have : Nontrivial Γ(N, ⊤) := (sections.trans compare).toEquiv.nontrivial
  have := baseChangeIsoOfFibreH1 R c 𝒱 ψ M hM fun K _ s V => (hfib K s V).1
  exact evaluation_nonzero (BaseChange.baseChangeSnd_snd' (cc := c) (ψ := ψ)) M

theorem pullback_map_counit_app_ne_zero_of_forall_fibre
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec
      (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (M : (pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H0 = 1)
    {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ T) :
    (Scheme.Modules.pullback (mapOnProdOver c x rfl)).map
      ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd c t)).counit.app M) ≠ 0 := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  exact pullback_map_counit_app_ne_zero_of_forall_fibre_of_twoAffineOpenCover
    R c (h𝔉 0).choose.twoAffineOpenCover t M hM hfib x

end AlgebraicGeometry.RelPicard
