/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.LocalGeometry.RationalPointStalk
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # The original residue field at a point over algebraic constants -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace AlgebraicGeometry.Scheme

universe u

/-- The original stalk's residue field embeds in the algebraic field of
definition of a chosen geometric cusp point. -/
theorem stalkResidue_isAlgebraic_of_algebraicPoint
    {k κ : Type u} [Field k] [Field κ] [Algebra k κ] [Algebra.IsAlgebraic k κ]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) (x : Spec (.of κ) ⟶ C)
    (hx : x ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k κ))) :
    let y := x (IsLocalRing.closedPoint κ)
    let A := C.presheaf.stalk y
    let : Algebra k A := stalkAlgebra c y
    Algebra.IsAlgebraic k (A ⧸ IsLocalRing.maximalIdeal A) := by
  intro y A kA
  let r := stalkClosedPointTo x
  have hR : CommRingCat.ofHom (algebraMap k A) ≫ r =
      CommRingCat.ofHom (algebraMap k κ) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra c y,
      ← Category.assoc]
    have hr : Spec.map r ≫ C.fromSpecStalk y = x := Spec_stalkClosedPointTo_fromSpecStalk x
    exact (congrArg (fun t => t ≫ c) hr).trans hx
  let ρ : A →ₐ[k] κ :=
    { r.hom with
      commutes' := fun a => congrArg (fun g : CommRingCat.of k ⟶ CommRingCat.of κ => g.hom a) hR }
  have hker : RingHom.ker ρ.toRingHom = IsLocalRing.maximalIdeal A := by
    change (⊥ : Ideal κ).comap r.hom = _
    rw [← IsLocalRing.maximalIdeal_eq_bot (R := κ)]
    exact IsLocalRing.maximalIdeal_comap r.hom
  let q : (A ⧸ IsLocalRing.maximalIdeal A) →ₐ[k] κ :=
    Ideal.Quotient.liftₐ _ ρ (fun a ha => RingHom.mem_ker.mp (hker.symm ▸ ha))
  let : Field (A ⧸ IsLocalRing.maximalIdeal A) := Ideal.Quotient.field _
  exact Algebra.IsAlgebraic.of_injective q q.injective

end AlgebraicGeometry.Scheme
