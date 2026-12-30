/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.LocallyFreePushforward
public import Nyll.SchemeTheory.Modules.Functoriality.BaseChangeIsomorphism
public import Nyll.SchemeTheory.Modules.Quasicoherent.IsoBaseChangeSectionsIsoFromTildeGamma
public import Nyll.SchemeTheory.Modules.Quasicoherent.QuasicoherentPullback
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleSectionsBaseChange

/-! Base change for sections on a two-affine cover. -/

open Stacks.AlgebraicGeometry.AffinePushforward (baseChangeNatTrans)

public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

open AlgebraicGeometry.Scheme.TwoAffineOpenCover

private theorem affine_test {R : CommRingCat.{u}} {M N : (Spec R).Modules} (f : M ⟶ N)
    (src : IsIso M.fromTildeΓ) (dst : IsIso N.fromTildeΓ)
    (sections : Function.Bijective ((moduleSpecΓFunctor (R := R)).map f)) : IsIso f := by
  have mapped : IsIso ((moduleSpecΓFunctor (R := R)).map f) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr sections
  have : IsIso (M.fromTildeΓ ≫ f) := by
    have eq : (tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map f) ≫ N.fromTildeΓ =
        M.fromTildeΓ ≫ f := (tilde.adjunction (R := R)).counit.naturality f
    rw [← eq]
    exact IsIso.comp_isIso' (Iso.isIso_hom ((tilde.functor R).mapIso
      (@asIso _ _ _ _ _ mapped))) dst
  exact IsIso.of_isIso_comp_left M.fromTildeΓ f

private theorem affine_generators {A : Type u} [CommRing A]
    (B : Type u) [CommRing B] [Algebra A B] (M : (Spec (.of A)).Modules)
    (iso : IsIso M.fromTildeΓ) :
    let P := (moduleSpecΓFunctor (R := .of A)).obj M
    ∃ e : B ⊗[A] P ≃ₗ[B] (moduleSpecΓFunctor (R := .of B)).obj ((Scheme.Modules.pullback
        (specMap A B)).obj M),
      ∀ m : P, e (1 ⊗ₜ[A] m) =
        (((pullbackPushforwardAdjunction (specMap A B)).unit.app M).app ⊤).hom m := by
  let f : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A B)
  let P := (moduleSpecΓFunctor (R := .of A)).obj M
  let T := (ModuleCat.restrictScalars f.hom).obj (ModuleCat.of B B)
  let scalar : B ≃ₗ[B] T := LinearEquiv.refl B B
  have : IsScalarTower A B T := by
    constructor
    intro a b x
    change (a • b) • (show B from x) = (algebraMap A B a) • (b • (show B from x))
    rw [Algebra.smul_def a b, mul_smul]
  let cast : B ⊗[A] P ≃ₗ[B] (ModuleCat.extendScalars f.hom).obj P :=
    TensorProduct.AlgebraTensorModule.congr scalar (LinearEquiv.refl A P)
  have eq := isIso_baseChange_sections_of_isIso_fromTildeGamma f M iso
  let lift := @asIso _ _ _ _ _ eq
  refine ⟨cast.trans lift.toLinearEquiv, fun m => ?_⟩
  refine (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply lift.hom m).symm.trans ?_
  simp only [lift, asIso_hom, Equiv.apply_symm_apply]; rfl

theorem isIso_baseChangeHom_of_twoAffineOpenCover
    {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} (π : X ⟶ Spec (.of A)) [Flat π]
    (𝒱 : X.TwoAffineOpenCover) (F : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj F ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (hfin : Module.Finite A (𝒱.sectionsOf π F).H0 ∧ Module.Finite A (𝒱.sectionsOf π F).H1)
    (hfib : ∀ (K : Type u) [Field K] [Algebra A K],
      Subsingleton ((𝒱.pullback π K).sectionsOf
        (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap A K))
        ((Scheme.Modules.pullback
          (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap A K))).obj F)).H1)
    (A' : Type u) [CommRing A'] [Algebra A A'] {X' : Scheme.{u}} (π' : X' ⟶ Spec (.of A')) (g' :
        X' ⟶ X)
    (hcart : IsPullback g' π' π (Scheme.TwoAffineOpenCover.specMap A A')) :
    IsIso ((baseChangeNatTrans hcart.w).app F) := by
  let p := specMap A A'
  let q := Limits.pullback.fst π p
  let d := Limits.pullback.snd π p
  let N := (Scheme.Modules.pullback q).obj F
  let P := (pushforward π).obj F
  let V := 𝒱.pullback π A'
  let square := Limits.pullback.condition (f := π) (g := p)
  let β := (baseChangeNatTrans square).app F
  apply (isIso_baseChangeHom_iff_of_isPullback hcart (IsPullback.of_hasPullback π p) F).mpr
  have iso : IsIso P.fromTildeΓ := isIso_fromTildeGamma_pushforward_of_locallyTrivial π 𝒱 F htriv
  have : P.IsQuasicoherent := (isQuasicoherent_iff_isIso_fromTildeΓ P).mpr iso
  have line : IsInvertible F := ⟨htriv⟩
  apply affine_test β ((isQuasicoherent_iff_isIso_fromTildeΓ _).mp (isQuasicoherent_pullback p P))
    (isIso_fromTildeGamma_pushforward_of_locallyTrivial d V N
      (line.pullback q).exists_trivialization)
  let S := 𝒱.sectionsOf π F
  let T := V.sectionsOf d N
  obtain ⟨_, stable, _⟩ := twoChartProjective π 𝒱 F line hfin hfib
  obtain ⟨l, r, b, hl, hr, ul, ur, _⟩ :=
    𝒱.exists_sectionsOf_baseChange_equiv_of_locallyTrivial π F htriv A'
  obtain ⟨ker, pair, _⟩ := S.compare_after_extension T l r b hl hr
  let cycles := (LinearEquiv.ofBijective (TwoChartCech.kerBaseChangeHom S.cechDiff A')
    (stable A')).trans ker
  let := moduleSectionsOfHom π F ⊤
  let := moduleSectionsOfHom d N ⊤
  obtain ⟨source, hs⟩ := 𝒱.exists_linearEquiv_sectionsOf_H0 π F
  obtain ⟨target, ht⟩ := V.exists_linearEquiv_sectionsOf_H0 d N
  let fromBase := (pushforwardChartSections π F).trans source
  let toFiber := (pushforwardChartSections d N).trans target
  let G := ((moduleSpecΓFunctor (R := .of A')).map β).hom
  obtain ⟨e, he⟩ := affine_generators A' P iso
  have comm := extension_square fromBase.toLinearMap (toFiber.toLinearMap.comp G) e cycles
  have gen : ∀ m, cycles (1 ⊗ₜ[A] fromBase m) = toFiber (G (e (1 ⊗ₜ[A] m))) := by
    intro m
    have unit : G (e (1 ⊗ₜ[A] m)) =
        (((pullbackPushforwardAdjunction q).unit.app F).app ⊤).hom m := by
      rw [he]
      refine (ConcreteCategory.congr_hom
        (unit_app_app_comp_baseChangeHom_app π p d q square F ⊤) m).trans ?_
      have id_on_top (i : (⊤ : (Limits.pullback π p).Opens) ⟶ ⊤) (z : Γ(N, ⊤)) :
          N.presheaf.map i.op z = z := by
        rw [Subsingleton.elim i (𝟙 _), op_id, CategoryTheory.Functor.map_id]; rfl
      exact id_on_top _ _
    rw [unit]
    apply Subtype.ext
    change (ker (TwoChartCech.kerBaseChangeHom S.cechDiff A'
      (1 ⊗ₜ[A] source (pushforwardChartSections π F m)))).val = (target _).val
    erw [pair, hs, ul, ur, ht]
    exact Prod.ext (Stacks.Cech.pullbackSections_map q F (le_top : 𝒱.U0 ≤ ⊤) m)
      (Stacks.Cech.pullbackSections_map q F (le_top : 𝒱.U1 ≤ ⊤) m)
  have eq : toFiber ∘ G ∘ e = cycles ∘ (LinearEquiv.baseChange A A' _ _ fromBase) :=
    funext fun z => (comm gen z).symm
  change Function.Bijective G
  apply (Function.Bijective.of_comp_iff _ e.bijective).mp
  apply (Function.Bijective.of_comp_iff' toFiber.bijective _).mp
  rw [eq]
  exact cycles.bijective.comp (LinearEquiv.baseChange A A' _ _ fromBase).bijective

end AlgebraicGeometry.Scheme.Modules
