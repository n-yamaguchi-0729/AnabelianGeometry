/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import StacksFrontier.AlgebraicGeometry.AffineClosedUnion.Sections
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.ClosedUnionPushoutClosedImmersion

/-! # Sections on two closed subschemes of a reduced scheme -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData Stacks.AffineClosedUnion
  Stacks.AffineAlgebraEquivalence

namespace AlgebraicGeometry.IsClosedImmersion

universe u

private noncomputable def appLEOver {X Y Z : Scheme.{u}} (U : X.Opens) (f : Y ⟶ X) (g : Z ⟶ X)
    (a : Z ⟶ Y) (h : a ≫ f = g) : Γ(Y, f ⁻¹ᵁ U) ⟶ Γ(Z, g ⁻¹ᵁ U) :=
  a.appLE _ _ (by rw [← Scheme.Hom.comp_preimage, h])

private theorem isIso_appLEOver {X Y Z : Scheme.{u}} (U : X.Opens) (f : Y ⟶ X) (g : Z ⟶ X)
    (a : Z ⟶ Y) [IsIso a] (h : a ≫ f = g) :
    IsIso (appLEOver U f g a h) := by
  have e : g ⁻¹ᵁ U = a ⁻¹ᵁ (f ⁻¹ᵁ U) := by rw [← Scheme.Hom.comp_preimage, h]
  change IsIso (a.app (f ⁻¹ᵁ U) ≫ Z.presheaf.map (homOfLE e.le).op)
  rw [show homOfLE e.le = eqToHom e from Subsingleton.elim _ _, eqToHom_op, eqToHom_map]
  infer_instance

private theorem app_comp_appLEOver {X Y Z : Scheme.{u}} (U : X.Opens) (f : Y ⟶ X)
    (g : Z ⟶ X) (a : Z ⟶ Y) (h : a ≫ f = g) :
    f.app U ≫ appLEOver U f g a h = g.app U := by
  erw [appLEOver, ← Scheme.Hom.comp_appLE]
  exact (appLE_congr_hom h _ le_rfl).trans (Scheme.Hom.appLE_eq_app g)

/-- The closed-union criterion of Stacks expressed in arbitrary pullback coordinates. -/
theorem app_injective_and_exists_of_app_pullback_eq_of_ker_inf
    {X Y₁ Y₂ : Scheme.{u}} {Z : Scheme.{u}} (i₁ : Y₁ ⟶ X) (i₂ : Y₂ ⟶ X)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    {p₁ : Z ⟶ Y₁} {p₂ : Z ⟶ Y₂} (sq : IsPullback p₁ p₂ i₁ i₂)
    (hIJ : i₁.ker ⊓ i₂.ker = ⊥)
    (U : X.Opens) :
    Function.Injective (fun f : Γ(X, U) => ((i₁.app U) f, (i₂.app U) f)) ∧
      ∀ (g₁ : Γ(Y₁, i₁ ⁻¹ᵁ U)) (g₂ : Γ(Y₂, i₂ ⁻¹ᵁ U)),
        Z.presheaf.map
            (eqToHom (show p₂ ⁻¹ᵁ (i₂ ⁻¹ᵁ U) = p₁ ⁻¹ᵁ (i₁ ⁻¹ᵁ
              U) by
              rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, sq.w])).op
          (p₁.app (i₁ ⁻¹ᵁ U) g₁) =
          p₂.app (i₂ ⁻¹ᵁ U) g₂ →
        ∃ f : Γ(X, U), (i₁.app U) f = g₁ ∧ (i₂.app U) f = g₂ := by
  let I := i₁.ker
  let J := i₂.ker
  let k₁ := inclusion (I := I) (J := I ⊔ J) le_sup_left
  let k₂ := inclusion (I := J) (J := I ⊔ J) le_sup_right
  let e₁ := kerIsoSubscheme i₁ I rfl
  let e₂ := kerIsoSubscheme i₂ J rfl
  have he₁ : e₁.inv ≫ i₁ = I.subschemeι := kerIsoSubscheme_inv_comp i₁ I rfl
  have he₂ : e₂.inv ≫ i₂ = J.subschemeι := kerIsoSubscheme_inv_comp i₂ J rfl
  have hp : IsPullback (k₁ ≫ e₁.inv) (k₂ ≫ e₂.inv) i₁ i₂ := by
    refine (isPullback_subscheme_sup X I J).of_iso (Iso.refl _) e₁.symm e₂.symm (Iso.refl _)
      ?_ ?_ ?_ ?_
    all_goals simp only [k₁, k₂, Iso.refl_hom, Iso.symm_hom, Category.id_comp,
      Category.comp_id, he₁, he₂]
  let e := hp.isoPullback ≪≫ sq.isoPullback.symm
  let q := p₂ ≫ i₂
  have hq₁ : p₁ ≫ i₁ = q := sq.w
  have hq₂ : p₂ ≫ i₂ = q := rfl
  have hgeom₁ : e.hom ≫ p₁ = k₁ ≫ e₁.inv := by
    rw [show e.hom = hp.isoPullback.hom ≫ sq.isoPullback.inv from rfl,
      Category.assoc, sq.isoPullback_inv_fst, hp.isoPullback_hom_fst]
  have hgeom₂ : e.hom ≫ p₂ = k₂ ≫ e₂.inv := by
    rw [show e.hom = hp.isoPullback.hom ≫ sq.isoPullback.inv from rfl,
      Category.assoc, sq.isoPullback_inv_snd, hp.isoPullback_hom_snd]
  have he : e.hom ≫ q = (I ⊔ J).subschemeι := by
    change e.hom ≫ p₂ ≫ i₂ = (I ⊔ J).subschemeι
    rw [← Category.assoc, hgeom₂, Category.assoc, he₂]
    exact inclusion_subschemeι le_sup_right
  let l₁ := appLEOver U i₁ I.subschemeι e₁.inv he₁
  let l₂ := appLEOver U i₂ J.subschemeι e₂.inv he₂
  let l := appLEOver U q (I ⊔ J).subschemeι e.hom he
  let a₁ := appLEOver U i₁ q p₁ hq₁
  let a₂ := appLEOver U i₂ q p₂ hq₂
  have hl₁ : IsIso l₁ := isIso_appLEOver U i₁ I.subschemeι e₁.inv he₁
  have hl₂ : IsIso l₂ := isIso_appLEOver U i₂ J.subschemeι e₂.inv he₂
  have hApp₁ : i₁.app U ≫ l₁ = I.subschemeι.app U := app_comp_appLEOver U i₁ _ e₁.inv he₁
  have hApp₂ : i₂.app U ≫ l₂ = J.subschemeι.app U := app_comp_appLEOver U i₂ _ e₂.inv he₂
  have hInt₁ : a₁ ≫ l = l₁ ≫ interRestrictLeft I J U := by
    simp only [a₁, l, l₁, appLEOver, interRestrictLeft, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr_hom hgeom₁ _ _
  have hInt₂ : a₂ ≫ l = l₂ ≫ interRestrictRight I J U := by
    simp only [a₂, l, l₂, appLEOver, interRestrictRight, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr_hom hgeom₂ _ _
  constructor
  · intro f g hfg
    have hf₁ := congrArg Prod.fst hfg
    have hf₂ := congrArg Prod.snd hfg
    apply app_ext_of_inf_eq_bot I J hIJ U
    · rw [← hApp₁]
      exact congrArg (fun x => l₁ x) hf₁
    · rw [← hApp₂]
      exact congrArg (fun x => l₂ x) hf₂
  · intro g₁ g₂ h
    have heq : q ⁻¹ᵁ U = p₁ ⁻¹ᵁ (i₁ ⁻¹ᵁ U) := by
      rw [← Scheme.Hom.comp_preimage, hq₁]
    have h' : a₁ g₁ = a₂ g₂ := by
      change (p₁.app (i₁ ⁻¹ᵁ U) ≫ Z.presheaf.map
        (homOfLE heq.le).op) g₁ = p₂.appLE (i₂ ⁻¹ᵁ U) (p₂ ⁻¹ᵁ (i₂ ⁻¹ᵁ U)) le_rfl g₂
      rw [show homOfLE heq.le = eqToHom heq from Subsingleton.elim _ _,
        Scheme.Hom.appLE_eq_app]
      exact h
    have hg : interRestrictLeft I J U (l₁ g₁) = interRestrictRight I J U (l₂ g₂) := by
      change (l₁ ≫ interRestrictLeft I J U) g₁ = (l₂ ≫ interRestrictRight I J U) g₂
      rw [← hInt₁, ← hInt₂]
      exact congrArg (fun x => l x) h'
    obtain ⟨f, hf₁, hf₂⟩ := exists_app_eq_of_inf_eq_bot I J hIJ U (l₁ g₁) (l₂ g₂) hg
    refine ⟨f, (ConcreteCategory.bijective_of_isIso l₁).1 ?_,
      (ConcreteCategory.bijective_of_isIso l₂).1 ?_⟩
    · change (i₁.app U ≫ l₁) f = l₁ g₁
      rwa [hApp₁]
    · change (i₂.app U ≫ l₂) f = l₂ g₂
      rwa [hApp₂]

/-- Sections on two closed pieces of a reduced scheme glue exactly when they agree on the
scheme-theoretic intersection. The maps here are the original pullback projections. -/
theorem app_injective_and_exists_of_app_pullback_eq_of_isReduced
    {X Y₁ Y₂ : Scheme.{u}} [IsReduced X] (i₁ : Y₁ ⟶ X) (i₂ : Y₂ ⟶ X)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (hcover : Set.range i₁.base ∪ Set.range i₂.base = Set.univ)
    (U : X.Opens) :
    Function.Injective (fun f : Γ(X, U) => ((i₁.app U) f, (i₂.app U) f)) ∧
      ∀ (g₁ : Γ(Y₁, i₁ ⁻¹ᵁ U)) (g₂ : Γ(Y₂, i₂ ⁻¹ᵁ U)),
        (pullback i₁ i₂).presheaf.map
            (eqToHom (show (pullback.snd i₁ i₂) ⁻¹ᵁ (i₂ ⁻¹ᵁ U) = (pullback.fst i₁ i₂) ⁻¹ᵁ (i₁ ⁻¹ᵁ
              U) by
              rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.condition])).op
          ((pullback.fst i₁ i₂).app (i₁ ⁻¹ᵁ U) g₁) =
          (pullback.snd i₁ i₂).app (i₂ ⁻¹ᵁ U) g₂ →
        ∃ f : Γ(X, U), (i₁.app U) f = g₁ ∧ (i₂.app U) f = g₂ := by
  exact app_injective_and_exists_of_app_pullback_eq_of_ker_inf i₁ i₂
    (IsPullback.of_hasPullback i₁ i₂) (ker_inf_ker_eq_bot i₁ i₂ hcover) U

/-- The restriction of the closed-cover statement to an affine open. -/
theorem app_injective_and_exists_of_app_pullback_eq_of_isAffineOpen
    {X Y₁ Y₂ : Scheme.{u}} [IsReduced X] (i₁ : Y₁ ⟶ X) (i₂ : Y₂ ⟶ X)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (hcover : Set.range i₁.base ∪ Set.range i₂.base = Set.univ)
    (U : X.Opens) (_hU : IsAffineOpen U) :
    Function.Injective (fun f : Γ(X, U) => ((i₁.app U) f, (i₂.app U) f)) ∧
      ∀ (g₁ : Γ(Y₁, i₁ ⁻¹ᵁ U)) (g₂ : Γ(Y₂, i₂ ⁻¹ᵁ U)),
        (pullback i₁ i₂).presheaf.map
            (eqToHom (show (pullback.snd i₁ i₂) ⁻¹ᵁ (i₂ ⁻¹ᵁ U) = (pullback.fst i₁ i₂) ⁻¹ᵁ (i₁ ⁻¹ᵁ
              U) by
              rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.condition])).op
          ((pullback.fst i₁ i₂).app (i₁ ⁻¹ᵁ U) g₁) =
          (pullback.snd i₁ i₂).app (i₂ ⁻¹ᵁ U) g₂ →
        ∃ f : Γ(X, U), (i₁.app U) f = g₁ ∧ (i₂.app U) f = g₂ := by
  exact app_injective_and_exists_of_app_pullback_eq_of_isReduced i₁ i₂ hcover U

end AlgebraicGeometry.IsClosedImmersion
