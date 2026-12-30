/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.Data.Fintype.EquivFin
public import StacksFrontier.AlgebraicGeometry.AffineProductClosedImmersion

/-! # Sections on intersections of affine opens of a separated scheme -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

/-- The global-sections comparison for open subschemes commutes with restriction. -/
theorem Scheme.Opens.topIso_hom_homOfLE_appTop {X : Scheme.{u}} {U W : X.Opens}
    (e : W ≤ U) (t : Γ(U.toScheme, ⊤)) :
    W.topIso.hom ((X.homOfLE e).appTop t) =
      X.presheaf.map (homOfLE e).op (U.topIso.hom t) := by
  have h := (Scheme.restrictFunctorΓ (X := X)).hom.naturality (homOfLE e).op
  change (X.homOfLE e).appTop ≫ W.topIso.hom =
    U.topIso.hom ≫ X.presheaf.map (homOfLE e).op at h
  exact congrArg (fun k : Γ(U.toScheme, ⊤) ⟶ Γ(X, W) ↦ k t) h

/-- For a separated morphism to an affine base, an intersection of affine opens
is affine and its sections are finite sums of products of restricted sections. -/
theorem IsSeparated.isAffineOpen_inf_and_exists_eq_sum_mul_of_isAffineOpen
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [IsAffine Y]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (U ⊓ V) ∧
    ∀ c : Γ(X, U ⊓ V), ∃ (n : ℕ) (a : Fin n → Γ(X, U)) (b : Fin n → Γ(X, V)),
      c = ∑ i : Fin n, X.presheaf.map (homOfLE inf_le_left).op (a i) *
        X.presheaf.map (homOfLE inf_le_right).op (b i) := by
  classical
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from f]
    infer_instance
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  let W := U ⊓ V
  let p : W.toScheme ⟶ U.toScheme := X.homOfLE inf_le_left
  let q : W.toScheme ⟶ V.toScheme := X.homOfLE inf_le_right
  let i : W.toScheme ⟶ pullback (terminal.from U.toScheme) (terminal.from V.toScheme) :=
    pullback.lift p q (terminal.hom_ext _ _)
  let h := isPullback_opens_inf U V
  let d := pullback.mapDesc U.ι V.ι (terminal.from X)
  let e := pullback.congrHom (terminal.comp_from U.ι) (terminal.comp_from V.ι)
  have hi : i = h.isoPullback.hom ≫ d ≫ e.hom := by
    apply pullback.hom_ext
    · simp only [i, p, d, e, Category.assoc, pullback.congrHom_hom, pullback.lift_fst,
        Category.comp_id, IsPullback.isoPullback_hom_fst]
    · simp only [i, q, d, e, Category.assoc, pullback.congrHom_hom, pullback.lift_snd,
        Category.comp_id, IsPullback.isoPullback_hom_snd]
  have hClosed : IsClosedImmersion i := by
    rw [hi]
    infer_instance
  obtain ⟨hW, hsurj⟩ := (isClosedImmersion_pullbackLift_terminal_iff p q).mp hClosed
  refine ⟨hW, ?_⟩
  let F : Γ(U.toScheme, ⊤) ⊗[ℤ] Γ(V.toScheme, ⊤) →+* Γ(X, W) :=
    W.topIso.hom.hom.comp (globalSectionsTensorLift p q).toRingHom
  have hF : Function.Surjective F :=
    (ConcreteCategory.bijective_of_isIso W.topIso.hom).2.comp hsurj
  intro c
  obtain ⟨t, ht⟩ := hF c
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset t
  refine ⟨S.card, (fun j ↦ U.topIso.hom (S.equivFin.symm j).val.1),
    (fun j ↦ V.topIso.hom (S.equivFin.symm j).val.2), ?_⟩
  rw [← ht, hS, map_sum, ← Finset.sum_coe_sort S]
  apply Fintype.sum_equiv S.equivFin
  intro s
  simp only [Equiv.symm_apply_apply]
  change W.topIso.hom (globalSectionsTensorLift p q (s.val.1 ⊗ₜ[ℤ] s.val.2)) = _
  rw [globalSectionsTensorLift_tmul, map_mul]
  exact congrArg₂ (· * ·) (Scheme.Opens.topIso_hom_homOfLE_appTop inf_le_left s.val.1)
    (Scheme.Opens.topIso_hom_homOfLE_appTop inf_le_right s.val.2)

end AlgebraicGeometry
