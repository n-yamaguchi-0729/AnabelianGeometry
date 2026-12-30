/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeBaseChange

/-!
# Relative Group Law exists is Pullback comp eq mul eq of is Pullback of comp eq
-/

@[expose] public section

universe u

section ProofImplementation

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace RelativeGroupLaw_exists_isPullback_comp_eq_mul_eq_of_isPullback_of_comp_eq

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace DescB

theorem baseChange_mul_fst {S S' : Type u} [CommRing S] [CommRing S']
    (u : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)} (G : RelativeGroupLaw S f)
    {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' (pullback.snd f
      u)) :
    ((G.baseChange u).mul t' x y).val ≫ pullback.fst f u =
      (G.mul (t' ≫ u)
        ⟨x.val ≫ pullback.fst f u, by rw [Category.assoc, pullback.condition, ← Category.assoc,
          x.property]⟩
        ⟨y.val ≫ pullback.fst f u,
          by rw [Category.assoc, pullback.condition, ← Category.assoc, y.property]⟩).val := by
  rw [RelativeGroupLaw.baseChange_mul, RelativeGroupLaw.baseChangePointOfBase_coe,
    pullback.lift_fst]
  rfl

theorem mul_val_congr {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    (G : RelativeGroupLaw S f) {T : Scheme.{u}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (h : t₁ = t₂)
    (P₁ Q₁ : SchemeHomOver t₁ f) (P₂ Q₂ : SchemeHomOver t₂ f) (hP : P₁.val = P₂.val) (hQ : Q₁.val =
      Q₂.val)
      :
    (G.mul t₁ P₁ Q₁).val = (G.mul t₂ P₂ Q₂).val := by
  have hp : SchemeHomOver.castBase h P₁ = P₂ := Subtype.ext hP
  have hq : SchemeHomOver.castBase h Q₁ = Q₂ := Subtype.ext hQ
  simpa only [hp, hq, SchemeHomOver.castBase_coe] using
    congrArg Subtype.val (G.mul_castBase h P₁ Q₁).symm

end DescB

end RelativeGroupLaw_exists_isPullback_comp_eq_mul_eq_of_isPullback_of_comp_eq
end AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs

namespace GoodReductionJacobian.RelativeGroupLaw



open _root_.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs in
open RelativeGroupLaw_exists_isPullback_comp_eq_mul_eq_of_isPullback_of_comp_eq in
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian in
open DescB in
theorem exists_isPullback_comp_eq_mul_eq_of_isPullback_of_comp_eq
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (L :
      RelativeGroupLaw R f)
    {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] (φ₁ : R₁ →+* R) (φ₂ : R₂ →+* R) (ψ : R₁ →+* R₂) (hψ
      : φ₂.comp ψ = φ₁)
    (A₁ : Scheme.{u}) (f₁ : A₁ ⟶ Spec (CommRingCat.of R₁)) (L₁ : RelativeGroupLaw R₁ f₁) (hA₁ :
      AbelianSchemePropertyBundle R₁ f₁)
    (a₁ : A ⟶ A₁) (ha₁ : IsPullback a₁ f f₁ (Spec.map (CommRingCat.ofHom φ₁)))
    (hLa₁ : (∀ (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f),
      (L.mul t P Q).val ≫ a₁ = (L₁.mul (t ≫ Spec.map (CommRingCat.ofHom φ₁))
        ⟨P.val ≫ a₁, by rw [Category.assoc, ha₁.w, ← Category.assoc, P.property]⟩
        ⟨Q.val ≫ a₁, by rw [Category.assoc, ha₁.w, ← Category.assoc, Q.property]⟩).val)) :
    ∃ (A₂ : Scheme.{u}) (f₂ : A₂ ⟶ Spec (CommRingCat.of R₂)) (L₂ : RelativeGroupLaw R₂ f₂) (_ :
      AbelianSchemePropertyBundle R₂ f₂)
      (a₂ : A ⟶ A₂) (ha₂ : IsPullback a₂ f f₂ (Spec.map (CommRingCat.ofHom φ₂)))
      (b : A₂ ⟶ A₁) (hb : IsPullback b f₂ f₁ (Spec.map (CommRingCat.ofHom ψ))) (_ : a₂ ≫ b = a₁),
      (∀ (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f),
      (L.mul t P Q).val ≫ a₂ = (L₂.mul (t ≫ Spec.map (CommRingCat.ofHom φ₂))
        ⟨P.val ≫ a₂, by rw [Category.assoc, ha₂.w, ← Category.assoc, P.property]⟩
        ⟨Q.val ≫ a₂, by rw [Category.assoc, ha₂.w, ← Category.assoc, Q.property]⟩).val) ∧
      (∀ (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of R₂)) (P Q : SchemeHomOver t f₂),
      (L₂.mul t P Q).val ≫ b = (L₁.mul (t ≫ Spec.map (CommRingCat.ofHom ψ))
        ⟨P.val ≫ b, by rw [Category.assoc, hb.w, ← Category.assoc, P.property]⟩
        ⟨Q.val ≫ b, by rw [Category.assoc, hb.w, ← Category.assoc, Q.property]⟩).val) := by
  obtain ⟨a₂, ha₂, hfst, hmul⟩ :=
    L.exists_baseChange_model_map φ₁ φ₂ ψ hψ L₁ a₁ ha₁ hLa₁
  let ι := Spec.map (CommRingCat.ofHom ψ)
  have hP := IsPullback.of_hasPullback f₁ ι
  refine ⟨pullback f₁ ι, pullback.snd f₁ ι, L₁.baseChange ι, hA₁.of_isPullback hP,
    a₂, ha₂, pullback.fst f₁ ι, hP, hfst, hmul, ?_⟩
  exact fun _ t P Q => baseChange_mul_fst ι L₁ t P Q
end GoodReductionJacobian.RelativeGroupLaw
end ProofImplementation
