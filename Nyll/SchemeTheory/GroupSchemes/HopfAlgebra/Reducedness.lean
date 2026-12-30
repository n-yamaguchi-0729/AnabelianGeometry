/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.TensorProduct.Maps
import StacksFrontier.RingTheory.HopfAlgebra.ReducedCharacteristicZero

import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! # Reduced Hopf algebras

Over a perfect field the image of a sufficiently high Frobenius is the
reduction. Compute its kernel first, then use ring and semilinear inverse
images to check finite generation and stability.
-/

@[expose] public section

namespace HopfAlgebra

open scoped TensorProduct

universe u v

/-- A single Frobenius exponent removes all nilpotents of a finite type subalgebra. -/
theorem exists_power_map_reduced_range {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {H : Type v} [CommRing H] [Nontrivial H] [Algebra k H]
    (K : Subalgebra k H) (hfg : K.FG) :
    ∃ (m : ℕ) (F : K →+* H), (∀ x : K, F x = (x : H) ^ p ^ m) ∧ IsReduced F.range := by
  have : Algebra.FiniteType k K := (Subalgebra.fg_iff_finiteType K).mp hfg
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing k K
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨m, hm⟩ := IsNoetherianRing.isNilpotent_nilradical K
  let F := K.val.toRingHom.comp (iterateFrobenius K p m)
  have eq : RingHom.ker F = nilradical K := by
    ext x
    rw [RingHom.mem_ker]
    constructor
    · intro hx
      exact ⟨p ^ m, Subtype.ext hx⟩
    · intro hx
      have le : m ≤ p ^ m := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
      have hz : x ^ p ^ m ∈ (nilradical K) ^ m :=
        Ideal.pow_le_pow_right le (Ideal.pow_mem_pow hx _)
      rw [hm, Ideal.zero_eq_bot, Ideal.mem_bot] at hz
      exact congrArg Subtype.val hz
  have : IsReduced (↥K ⧸ RingHom.ker F) := by
    rw [eq]
    exact (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical ⊥)
  let e := (RingHom.quotientKerEquivRange F).symm
  exact ⟨m, F, fun _ => rfl, isReduced_of_injective e.toRingHom e.injective⟩

theorem exists_subalgebra_pow_char_pow_isReduced
    {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K) (hfg : K.FG) :
    ∃ (r : ℕ) (K' : Subalgebra k H), K' ≤ K ∧ K'.FG ∧ IsReduced ↥K' ∧
      (K' : Set H) = {y : H | ∃ x ∈ K, y = x ^ p ^ r} ∧
      (∀ x ∈ K', Coalgebra.comul (R := k) x ∈
        Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b}) ∧
      (∀ x ∈ K', HopfAlgebra.antipode k x ∈ K') := by
  classical
  have : Nontrivial H := Bialgebra.nontrivial k
  have : CharP H p := charP_of_injective_algebraMap (algebraMap k H).injective p
  obtain ⟨m, F, value, red⟩ := exists_power_map_reduced_range p K hfg
  let D : Subalgebra k H :=
    { toSubsemiring := F.range.toSubsemiring
      algebraMap_mem' := fun c => by
        let d := (frobeniusEquiv k p).symm^[m] c
        refine ⟨⟨algebraMap k H d, K.algebraMap_mem d⟩, ?_⟩
        rw [value]
        exact (map_pow (algebraMap k H) d (p ^ m)).symm.trans
          (congrArg (algebraMap k H) (iterate_frobeniusEquiv_symm_pow_p_pow k p c m)) }
  have image : ∀ y, y ∈ D ↔ ∃ x ∈ K, y = x ^ p ^ m := by
    intro y
    exact ⟨fun ⟨x, e⟩ => ⟨x.val, x.property, e.symm.trans (value x)⟩,
      fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, (value _).trans e.symm⟩⟩
  have into (x : H) (hx : x ∈ K) : x ^ p ^ m ∈ D := (image _).mpr ⟨x, hx, rfl⟩
  refine ⟨m, D, ?_, ?_, red, Set.ext image, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (image y).mp hy
    exact K.pow_mem hx _
  · obtain ⟨s, hs⟩ := hfg
    let P := iterateFrobenius H p m
    let M := Algebra.adjoin k (↑(s.image P) : Set H)
    let U : Subalgebra k H :=
      { toSubsemiring := M.toSubsemiring.comap P
        algebraMap_mem' := fun c => by
          change (algebraMap k H c) ^ p ^ m ∈ M
          exact M.pow_mem (M.algebraMap_mem _) _ }
    have sub : K ≤ U := by
      rw [← hs]
      exact Algebra.adjoin_le fun x hx =>
        show P x ∈ M from Algebra.subset_adjoin (Finset.mem_image_of_mem P hx)
    refine ⟨s.image P, le_antisymm (Algebra.adjoin_le ?_) ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact into x (hs ▸ Algebra.subset_adjoin hx)
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (image y).mp hy
      exact sub hx
  · have : Nontrivial (H ⊗[k] H) := Bialgebra.nontrivial k
    have : CharP (H ⊗[k] H) p :=
      charP_of_injective_algebraMap (algebraMap k (H ⊗[k] H)).injective p
    let P : (H ⊗[k] H) →ₛₗ[iterateFrobenius k p m] (H ⊗[k] H) :=
      { toFun := iterateFrobenius (H ⊗[k] H) p m
        map_add' := map_add _
        map_smul' := fun a z => by
          change (a • z) ^ p ^ m = a ^ p ^ m • z ^ p ^ m
          rw [smul_pow] }
    let W := Submodule.span k {t : H ⊗[k] H | ∃ a ∈ D, ∃ b ∈ D, t = a ⊗ₜ[k] b}
    have stable : Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b} ≤
        W.comap P := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change (a ⊗ₜ[k] b) ^ p ^ m ∈ W
      rw [Algebra.TensorProduct.tmul_pow]
      exact Submodule.subset_span ⟨_, into a ha, _, into b hb, rfl⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (image y).mp hy
    change Bialgebra.comulAlgHom k H (x ^ p ^ m) ∈ W
    rw [map_pow]
    exact stable (hΔ x hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (image y).mp hy
    change antipodeAlgHom k H (x ^ p ^ m) ∈ D
    rw [map_pow]
    exact into _ (hS x hx)

/-- A finite-type commutative Hopf algebra over a characteristic-zero field is reduced. -/
theorem isReduced_of_finiteType_of_charZero
    (K : Type u) [Field K] [CharZero K]
    (A : Type v) [CommRing A] [HopfAlgebra K A] [Algebra.FiniteType K A] :
    IsReduced A := by
  -- Lift the base so that the field and the scalar extension have the same universe.
  let L := ULift.{v} K
  let : CharZero L := (ULift.ringEquiv : L ≃+* K).toRingHom.charZero
  let : IsReduced (L ⊗[K] A) :=
    HopfAlgebra.isReduced_of_charZero_of_finiteType L (L ⊗[K] A)
  let e : L ⊗[K] A ≃ₐ[K] A :=
    (Algebra.TensorProduct.congr (ULift.algEquiv : L ≃ₐ[K] K)
      AlgEquiv.refl).trans (Algebra.TensorProduct.lid K A)
  exact isReduced_of_injective e.symm.toRingEquiv.toRingHom e.symm.injective

/-- A finite-type commutative Hopf algebra over an algebraically closed field of characteristic
zero is reduced. -/
theorem isReduced_of_finiteType_of_isAlgClosed_of_charZero
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (A : Type v) [CommRing A] [HopfAlgebra K A] [Algebra.FiniteType K A] :
    IsReduced A :=
  isReduced_of_finiteType_of_charZero K A

end HopfAlgebra
