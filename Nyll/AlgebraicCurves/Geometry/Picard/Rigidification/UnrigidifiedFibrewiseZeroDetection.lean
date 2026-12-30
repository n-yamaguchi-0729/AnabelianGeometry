/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.UnrigidifiedAlgEquivZero

/-! # Detecting fibrewise algebraic equivalence after extension of the test field -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard.Unrigidified

/-- The geometric-fibre condition descends if all geometric points of the test
scheme lift to the new test scheme with the original residue fields. -/
theorem fibrewiseZero_of_pullback_of_geometricPoints_lift
    {K : Type u} [CommRing K] {C T T' : Scheme.{u}} {c : C ⟶ Spec (.of K)}
    {t : T ⟶ Spec (.of K)} {t' : T' ⟶ Spec (.of K)}
    (ψ : SchemeHomOver t' t) {M : LineBundle c t}
    (h : FibrewiseZero (pullbackAlong ψ M))
    (hlift : ∀ (A : Type u) [Field A] [IsAlgClosed A] (s : Spec (.of A) ⟶ T),
      ∃ a : Spec (.of A) ⟶ T', a ≫ ψ.val = s) : FibrewiseZero M := by
  intro A _ _ s
  obtain ⟨a, ha⟩ := hlift A s
  subst s
  let f := baseChangeSnd c ψ
  let p := pullback.fst (pullback.snd c t') a
  have ht : (a ≫ ψ.val) ≫ t = a ≫ t' := by rw [Category.assoc, ψ.property]
  let e' := fibreIso c t' a (a ≫ t') rfl
  let e₀ := fibreIso c t (a ≫ ψ.val) (a ≫ t') ht
  let e := e' ≪≫ e₀.symm
  have hInv : e.inv = e₀.hom ≫ e'.inv := rfl
  have he : e.inv ≫ fibreAt c t' a = fibreAt c t (a ≫ ψ.val) := by
    rw [hInv, Category.assoc]
    exact (congrArg (e₀.hom ≫ ·) (fibreIso_inv_fibreAt c t' a (a ≫ t') rfl)).trans
      (fibreIso_hom_snd c t (a ≫ ψ.val) (a ≫ t') ht)
  let a' : SchemeHomOver (a ≫ t') t' := ⟨a, rfl⟩
  have hp' : e'.inv ≫ p = baseChangeSnd c a' := by
    have h := fibreIso_hom_baseChangeSnd c t' a (a ≫ t') rfl
    change e'.hom ≫ baseChangeSnd c a' = p at h
    rw [← h, Iso.inv_hom_id_assoc]
  have hp : e.inv ≫ (p ≫ f) = pullback.fst (pullback.snd c t) (a ≫ ψ.val) := by
    rw [hInv, Category.assoc, ← Category.assoc e'.inv p f, hp']
    change e₀.hom ≫ (baseChangeSnd c a' ≫ baseChangeSnd c ψ) = _
    rw [baseChangeSnd_comp]
    exact fibreIso_hom_baseChangeSnd c t (a ≫ ψ.val) (a ≫ t') ht
  have h' := (h A a).pullback e.inv he
  exact h'.of_iso ((Scheme.Modules.pullback e.inv).mapIso
    ((Scheme.Modules.pullbackComp p f).app M.val) ≪≫
    (Scheme.Modules.pullbackComp e.inv (p ≫ f)).app M.val ≪≫
    (Scheme.Modules.pullbackCongr hp).app M.val)

/-- The geometric-fibre zero condition can be checked after a finite extension
of the test field. -/
theorem fibrewiseZero_of_pullback_fieldExtension
    {R K L : Type u} [CommRing R] [Field K] [Field L] [Algebra K L] [Module.Finite K L]
    {C : Scheme.{u}} {c : C ⟶ Spec (.of R)} {t : Spec (.of K) ⟶ Spec (.of R)}
    {t' : Spec (.of L) ⟶ Spec (.of R)}
    (ψ : SchemeHomOver t' t)
    (hψ : ψ.val = Spec.map (CommRingCat.ofHom (algebraMap K L)))
    {M : LineBundle c t} (h : FibrewiseZero (pullbackAlong ψ M)) : FibrewiseZero M := by
  apply fibrewiseZero_of_pullback_of_geometricPoints_lift ψ h
  intro A _ _ s
  let m := Spec.preimage s
  let : Algebra K A := m.hom.toAlgebra
  let j : L →ₐ[K] A := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom j.toRingHom), ?_⟩
  rw [hψ, ← Spec.map_comp, ← Spec.map_preimage s]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext j.commutes)

end AlgebraicGeometry.RelPicard.Unrigidified
