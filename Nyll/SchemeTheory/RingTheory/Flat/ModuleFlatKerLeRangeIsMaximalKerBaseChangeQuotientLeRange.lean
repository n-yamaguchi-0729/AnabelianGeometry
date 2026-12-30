/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Data.Nat.Init
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import StacksFrontier.Algebra.Homology.FlatComplexTopDegree

/-! # Detection of exactness on closed fibers -/

public section

open TensorProduct

universe u

/-- Every nonzero finite module has a quotient detected at a closed point. -/
private theorem simpleImage {R H : Type u} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup H] [Module R H] [Module.Finite R H] [Nontrivial H] :
    ∃ m : Ideal R, m.IsMaximal ∧ ∃ χ : H →ₗ[R] R ⧸ m, Function.Surjective χ := by
  obtain ⟨P, maximal, _⟩ :=
    (eq_top_or_exists_le_coatom (⊥ : Submodule R H)).resolve_left bot_ne_top
  obtain ⟨m, hm, ⟨e⟩⟩ :=
    isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr maximal)
  exact ⟨m, hm, e.toLinearMap.comp P.mkQ, e.surjective.comp P.mkQ_surjective⟩

/-- A last nonzero homology class remains visible after reduction at some maximal ideal. -/
theorem Module.Flat.ker_le_range_of_forall_isMaximal_ker_baseChange_quotient_le_range
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbd : ∀ i, n ≤ i → Subsingleton (C i))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i +
        1))).subtype))
    (hfib : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal] (i : ℕ),
      LinearMap.ker ((d (i + 1)).baseChange (R ⧸ 𝔪)) ≤ LinearMap.range ((d i).baseChange (R ⧸ 𝔪))) :
    ∀ i : ℕ, LinearMap.ker (d (i + 1)) ≤ LinearMap.range (d i) := by
  classical
  let bad : ℕ → Prop := fun i => ¬ LinearMap.ker (d (i + 1)) ≤ LinearMap.range (d i)
  have bound (i : ℕ) (hi : bad i) : i ≤ n := by
    by_contra gt
    exact hi fun x _ => ⟨0, (hbd (i + 1) (by omega)).elim _ _⟩
  intro i
  by_contra hi
  let j := Nat.findGreatest bad n
  have last : bad j := Nat.findGreatest_spec (P := bad) (bound i hi) hi
  have tail (k : ℕ) (hk : j + 1 ≤ k) : Function.Exact (d k) (d (k + 1)) := by
    apply LinearMap.exact_of_comp_eq_zero_of_ker_le_range (hdd k)
    by_contra fail
    exact Nat.findGreatest_is_greatest (P := bad) hk (bound k fail) fail
  let Z := LinearMap.ker (d (j + 1))
  let B := (LinearMap.range (d j)).comap Z.subtype
  let : Module.Finite R (Z ⧸ B) := hfin j
  let : Nontrivial (Z ⧸ B) := by
    apply not_subsingleton_iff_nontrivial.mp
    intro trivial
    apply last
    intro y hy
    have all : B = ⊤ := Submodule.Quotient.subsingleton_iff.mp trivial
    exact (show (⟨y, hy⟩ : Z) ∈ B by rw [all]; exact Submodule.mem_top)
  obtain ⟨m, hm, χ, onto⟩ := simpleImage (R := R) (H := Z ⧸ B)
  let A := R ⧸ m
  let ψ : Z →ₗ[R] A := χ.comp B.mkQ
  have surj : Function.Surjective ψ := onto.comp B.mkQ_surjective
  obtain ⟨z, hz⟩ := surj 1
  let δ := (d j).codRestrict Z fun x =>
    LinearMap.range_le_ker_iff.mpr (hdd j) ⟨x, rfl⟩
  have kills : ψ ∘ₗ δ = 0 := by
    apply LinearMap.ext
    intro x
    change χ (B.mkQ (δ x)) = 0
    rw [show B.mkQ (δ x) = 0 from (Submodule.Quotient.mk_eq_zero B).mpr ⟨x, rfl⟩, map_zero]
  have cycle : (1 : A) ⊗ₜ[R] (z : C (j + 1)) ∈ LinearMap.ker ((d (j + 1)).baseChange A) := by
    rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, LinearMap.mem_ker.mp z.property, tmul_zero]
  obtain ⟨y, hy⟩ := hfib m j cycle
  have boundary : δ.baseChange A y = (1 : A) ⊗ₜ[R] z := by
    have inj : Function.Injective (Z.subtype.baseChange A) :=
      Stacks.FlatComplexTopDegree.lTensor_ker_subtype_injective d (j + 1) n hbd tail A
    apply inj
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      show Z.subtype ∘ₗ δ = d j from rfl, LinearMap.baseChange_tmul]
    exact hy
  have vanish : (1 : A) ⊗ₜ[R] (1 : A) = 0 := by
    calc
      _ = ψ.baseChange A ((1 : A) ⊗ₜ[R] z) := by rw [LinearMap.baseChange_tmul, hz]
      _ = 0 := by
        rw [← boundary, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, kills,
          LinearMap.baseChange_zero, LinearMap.zero_apply]
  have impossible := congrArg (Algebra.TensorProduct.lmul' R (S := A)) vanish
  rw [Algebra.TensorProduct.lmul'_apply_tmul, one_mul, map_zero] at impossible
  exact one_ne_zero impossible
