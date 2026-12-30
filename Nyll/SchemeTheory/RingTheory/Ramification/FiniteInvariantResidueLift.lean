module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Invariant.Basic

/-!
# Finite invariant residue lifts through native ring maps

Equip the domain with the two local quotient algebra structures defined by
the injective map from the kernel quotient. Mathlib restricts the automorphism
to that quotient and lifts the restriction to a single stabilizer element.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Inertia

/-- For a finite invariant action, a target automorphism fixing the original
coefficient map lifts to one group element on the entire coefficient image.
The conclusion is an equation in the target ring for each original element. -/
theorem finiteInvariantRingHom_exists_lift
    {A C T H : Type*} [CommRing A] [CommRing C] [CommRing T] [IsDomain T]
    [Algebra A C] [Group H] [Finite H] [MulSemiringAction H C]
    [SMulCommClass H A C] [Algebra.IsInvariant A C H]
    (f : C →+* T) (φ : T ≃+* T)
    (hφ : φ.toRingHom.comp (f.comp (algebraMap A C)) = f.comp (algebraMap A C)) :
    ∃ h : H, ∀ c : C, f.toFun (h • c) = φ.toRingHom.toFun (f.toFun c) := by
  let q := RingHom.ker f
  let p := q.under A
  have : q.IsPrime := RingHom.ker_isPrime f
  have : q.LiesOver p := ⟨rfl⟩
  let k : C ⧸ q →+* T := RingHom.kerLift f
  let : Algebra (C ⧸ q) T := k.toAlgebra
  let : Algebra (A ⧸ p) T := (k.comp (algebraMap (A ⧸ p) (C ⧸ q))).toAlgebra
  have : IsScalarTower (A ⧸ p) (C ⧸ q) T := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul (C ⧸ q) T :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.kerLift_injective f)
  let σ : T ≃ₐ[A ⧸ p] T :=
    AlgEquiv.ofCommutes φ fun z => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      change φ (k (algebraMap (A ⧸ p) (C ⧸ q) (Ideal.Quotient.mk p a))) =
        k (algebraMap (A ⧸ p) (C ⧸ q) (Ideal.Quotient.mk p a))
      rw [Ideal.Quotient.algebraMap_mk_of_liesOver]
      exact DFunLike.congr_fun hφ a
  obtain ⟨τ, restrict⟩ := Ideal.Quotient.exists_algEquiv_fixedPoint_quotient_under H p q σ
  obtain ⟨h, rfl⟩ := Ideal.Quotient.stabilizerHom_surjective H p q τ
  refine ⟨h.val, fun c => ?_⟩
  have hc := restrict (Ideal.Quotient.mk q c)
  rw [Ideal.Quotient.stabilizerHom_apply] at hc
  exact hc

end EtaleFundamentalGroups.Inertia
