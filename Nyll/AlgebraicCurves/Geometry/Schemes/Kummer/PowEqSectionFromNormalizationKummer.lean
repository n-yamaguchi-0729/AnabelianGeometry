/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring.RingNF
import Mathlib.FieldTheory.KummerPolynomial
import Nyll.SchemeTheory.Normalization.FiniteSeparable

/-! # A section of the normalization gives a Kummer root

First shrink to an affine neighbourhood where the radicand is regular.
The root there belongs to the integral closure, so the section evaluates
it in the original ring of sections.
-/

public section
universe u
open CategoryTheory

namespace AlgebraicGeometry

private theorem integral_root {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (n : ℕ) (a : R) (b : B) (eq : b ^ n = algebraMap R B a) :
    ∃ z : integralClosure R B, z ^ n = algebraMap R (integralClosure R B) a := by
  cases n with
  | zero =>
    refine ⟨1, Subtype.ext ?_⟩
    rw [pow_zero] at eq
    rw [pow_zero]
    exact eq
  | succ n =>
    have integral : _root_.IsIntegral R b := _root_.IsIntegral.of_pow (Nat.succ_pos n) (by
      rw [eq]
      exact isIntegral_algebraMap)
    exact ⟨⟨b, integral⟩, Subtype.ext eq⟩

theorem Scheme.Hom.root_of_normalization_section {X Y : Scheme.{u}} (q : Y ⟶ X)
    [QuasiCompact q] [QuasiSeparated q] (s : X ⟶ q.normalization)
    (hs : s ≫ q.fromNormalization = 𝟙 X) {V : X.Opens} (aff : IsAffineOpen V)
    (n : ℕ) (a : Γ(X, V)) (b : Γ(Y, q ⁻¹ᵁ V)) (eq : b ^ n = q.app V a) :
    ∃ x : Γ(X, V), x ^ n = a := by
  let := (q.app V).hom.toAlgebra
  obtain ⟨z, hz⟩ := integral_root (R := Γ(X, V)) n a b eq
  have inc : V ≤ s ⁻¹ᵁ (q.fromNormalization ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, hs] ; exact le_rfl
  let r := s.appLE (q.fromNormalization ⁻¹ᵁ V) V inc
  have retract : q.fromNormalization.app V ≫ r = 𝟙 _ := by
    unfold r
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    have id (f : X ⟶ X) (e : f = 𝟙 X) (h : V ≤ f ⁻¹ᵁ V) : f.appLE V V h = 𝟙 _ := by
      subst f
      exact (Scheme.Hom.appLE_eq_app (𝟙 X) (U := V)).trans (Scheme.Hom.id_app V)
    exact id _ hs _
  let eval := (q.normalizationObjIso aff).inv ≫ r
  refine ⟨eval.hom z, ?_⟩
  rw [← map_pow, hz]
  rw [q.fromNormalization_app aff, Category.assoc] at retract
  exact ConcreteCategory.congr_hom retract a

theorem exists_pow_eq_of_section_fromNormalization_kummer
    {X : Scheme.{u}} [IsIntegral X] (k : ℕ) (g : X.functionField) (_hg : g ≠ 0)
    (s : X ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ k - Polynomial.C g : Polynomial X.functionField)))) ≫
      X.fromSpecStalk (genericPoint X)).normalization)
    (hs : s ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ k - Polynomial.C g : Polynomial X.functionField)))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization = 𝟙 X) :
    ∃ f : X.functionField, f ^ k = g := by
  obtain ⟨U, hU, a, ha⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) g
  obtain ⟨V, aff, hV, inc⟩ := exists_isAffineOpen_mem_and_subset
    (X := X) (x := genericPoint X) (U := U) hU
  let t : Γ(X, V) := X.presheaf.map (homOfLE inc).op a
  have ht : X.presheaf.germ V (genericPoint X) hV t = g :=
    (X.presheaf.germ_res_apply (homOfLE inc) _ hV a).trans ha
  let P : Polynomial X.functionField := Polynomial.X ^ k - Polynomial.C g
  let B := CommRingCat.of (AdjoinRoot P)
  let i : X.presheaf.stalk (genericPoint X) ⟶ B := CommRingCat.ofHom
    (algebraMap X.functionField (AdjoinRoot P))
  let q := Spec.map i ≫ X.fromSpecStalk (genericPoint X)
  let j : B ⟶ Γ(Spec B, q ⁻¹ᵁ V) :=
    (Scheme.ΓSpecIso B).inv ≫ (Spec B).presheaf.map (homOfLE le_top).op
  have eq : j.hom (AdjoinRoot.root P) ^ k = q.app V t := by
    rw [← map_pow, show AdjoinRoot.root P ^ k = i g from root_X_pow_sub_C_pow k g]
    unfold q
    rw [Scheme.generic_coordinates hV]
    exact congrArg j (congrArg i ht.symm)
  obtain ⟨b, hb⟩ := q.root_of_normalization_section s hs aff k t _ eq
  refine ⟨(X.presheaf.germ V (genericPoint X) hV).hom b, ?_⟩
  rw [← map_pow, hb]
  exact ht

end AlgebraicGeometry
