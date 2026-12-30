/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.KummerPolynomial
public import StacksFrontier.LinearAlgebra.ExteriorPower.Localization
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.Order.Zorn
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.LocalProperties.Submodule
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.PrimeField
import StacksFrontier.RingTheory.Kaehler.PerfectField
import StacksFrontier.RingTheory.Kaehler.PushoutBaseChange
import StacksFrontier.RingTheory.Kaehler.BaseChange

/-!
# Base change, localization and exterior powers of Kähler differentials
-/

@[expose] public section

section

open TensorProduct KaehlerDifferential

universe u

/-- Base change preserves the relations in a surjective presentation.
No flatness is needed, since only the image of the relation module matters. -/
private theorem ker_baseChange_of_surjection {S V W : Type*} [CommRing S]
    [AddCommGroup V] [AddCommGroup W] [Module S V] [Module S W]
    (T : Type*) [CommRing T] [Algebra S T] (f : V →ₗ[S] W) (hf : Function.Surjective f) :
    LinearMap.ker (f.baseChange T) = (LinearMap.ker f).baseChange T := by
  ext x
  exact lTensor_exact T (LinearMap.exact_subtype_ker_map f) hf x

/-- The conormal relations after extending the coefficients from A to R'. -/
theorem KaehlerDifferential.ker_baseChange_mapBaseChange_of_surjective
    {R C A R' : Type u} [CommRing R] [CommRing C] [CommRing A] [CommRing R']
    [Algebra R C] [Algebra R A] [Algebra C A] [IsScalarTower R C A]
    (hsurj : Function.Surjective (algebraMap C A))
    [Algebra A R'] [Algebra C R'] [IsScalarTower C A R'] :
    LinearMap.ker ((mapBaseChange R C A).baseChange R') =
      Submodule.span R' (Set.range fun x : RingHom.ker (algebraMap C A) =>
        (1 : R') ⊗ₜ[A] ((1 : A) ⊗ₜ[C] D R C x.val)) := by
  let f := mapBaseChange R C A
  have hf : Function.Surjective f := mapBaseChange_surjective R C A hsurj
  let rel : RingHom.ker (algebraMap C A) → A ⊗[C] Ω[C⁄R] :=
    fun x => (1 : A) ⊗ₜ[C] D R C x.val
  have hrel : (LinearMap.ker f : Set (A ⊗[C] Ω[C⁄R])) = Set.range rel := by
    ext v
    change mapBaseChange R C A v = 0 ↔ _
    rw [exact_kerCotangentToTensor_mapBaseChange R C A hsurj v]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ x
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨Ideal.toCotangent _ y, rfl⟩
  change LinearMap.ker (f.baseChange R') = _
  rw [ker_baseChange_of_surjection R' f hf, Submodule.baseChange_eq_span, Submodule.map_coe,
    hrel]
  exact congrArg (Submodule.span R') (Set.range_comp _ _).symm

/-- The conormal relations after extending the coefficients from A to R'. -/
theorem KaehlerDifferential.nonempty_baseChange_linearEquiv_quotient_span_tmul_D_of_surjective
    {R C A R' : Type u} [CommRing R] [CommRing C] [CommRing A] [CommRing R']
    [Algebra R C] [Algebra R A] [Algebra C A] [IsScalarTower R C A]
    (hsurj : Function.Surjective (algebraMap C A))
    [Algebra A R'] [Algebra C R'] [IsScalarTower C A R'] :
    Nonempty ((R' ⊗[A] Ω[A⁄R]) ≃ₗ[R']
      ((R' ⊗[C] Ω[C⁄R]) ⧸ Submodule.span R'
        (Set.range fun f : RingHom.ker (algebraMap C A) => (1 : R') ⊗ₜ[C] D R C (f : C)))) := by
  let f := mapBaseChange R C A
  have hf : Function.Surjective f := mapBaseChange_surjective R C A hsurj
  let e := AlgebraTensorModule.cancelBaseChange C A R' R' Ω[C⁄R]
  refine ⟨(LinearMap.quotKerEquivOfSurjective (f.baseChange R')
    (LinearMap.baseChange_surjective R' hf)).symm.trans (Submodule.Quotient.equiv _ _ e ?_)⟩
  dsimp only [f]
  rw [ker_baseChange_mapBaseChange_of_surjective hsurj, Submodule.map_span, ← Set.range_comp]
  simp only [e, Function.comp_def, LinearEquiv.coe_toLinearMap,
    AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

end

section
universe u

open TensorProduct KaehlerDifferential

/-- Étale base change for differentials of a localized tensor product, followed
by localization of the base ring (Stacks 00RT). -/
theorem KaehlerDifferential.bijective_map_comp_mapBaseChange_of_isLocalization_tensorProduct
    (R A A' B C : Type u) [CommRing R] [CommRing A] [CommRing A'] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']
    [Algebra R C] [Algebra A C] [Algebra A' C] [Algebra B C]
    [IsScalarTower R A C] [IsScalarTower R B C] [IsScalarTower A A' C] [IsScalarTower R A' C]
    (M : Submonoid A) [IsLocalization M A']
    [Algebra (A ⊗[R] B) C] [IsScalarTower A (A ⊗[R] B) C]
    (hB : (algebraMap (A ⊗[R] B) C).comp Algebra.TensorProduct.includeRight.toRingHom = algebraMap
        B C)
    (N : Submonoid (A ⊗[R] B)) [IsLocalization N C] :
    Function.Bijective
      ((KaehlerDifferential.map R A' C C).restrictScalars C ∘ₗ KaehlerDifferential.mapBaseChange R
          B C) := by
  let _ : Algebra B (A ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower B (A ⊗[R] B) C :=
    IsScalarTower.of_algebraMap_eq fun b => (DFunLike.congr_fun hB b).symm
  have : Algebra.FormallyEtale (A ⊗[R] B) C := Algebra.FormallyEtale.of_isLocalization N
  let e := tensorKaehlerEquivOfFormallyEtalePushout R B A (A ⊗[R] B) C
  let d := KaehlerDifferential.map A A' C C
  let F := (KaehlerDifferential.map R A' C C).restrictScalars C ∘ₗ mapBaseChange R B C
  suffices F = d ∘ₗ e.toLinearMap by
    change Function.Bijective F
    rw [this]
    exact (omega_localization_base A C M A').comp e.bijective
  apply AlgebraTensorModule.ext
  intro c ω
  have : SMulCommClass A' B C :=
    ⟨fun x y z => by simp only [Algebra.smul_def, mul_left_comm]⟩
  have gen : F.restrictScalars B ∘ₗ TensorProduct.mk B C Ω[B⁄R] 1 =
      (d ∘ₗ e.toLinearMap).restrictScalars B ∘ₗ TensorProduct.mk B C Ω[B⁄R] 1 := by
    refine LinearMap.ext_on_range (span_range_derivation R B) ?_
    intro b
    change F ((1 : C) ⊗ₜ[B] D R B b) = d (e ((1 : C) ⊗ₜ[B] D R B b))
    simp only [F, d, e, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      mapBaseChange_tmul, one_smul, map_D, tensorKaehlerEquivOfFormallyEtalePushout_tmul_D,
      Algebra.algebraMap_self, RingHom.id_apply]
  have h : c ⊗ₜ[B] ω = c • ((1 : C) ⊗ₜ[B] ω) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  rw [h, map_smul, map_smul]
  exact congrArg (c • ·) (DFunLike.congr_fun gen ω)

end

namespace IsLocalizedModule

/-- A section on D(b) vanishing on D(ab) is killed by a power of a. -/
private theorem overlap_torsion {R : Type*} [CommRing R] (a b : R)
    {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N) [IsLocalizedModule (Submonoid.powers b) f]
    (g : M →ₗ[R] P) [IsLocalizedModule (Submonoid.powers (a * b)) g]
    (r : N →ₗ[R] P) (hr : r.comp f = g) (z : N) (hz : r z = 0) :
    ∃ n : ℕ, a ^ n • z = 0 := by
  obtain ⟨⟨x, u⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers b) f z
  change u.val • z = f x at hx
  have h : g x = 0 := by
    rw [← hr, LinearMap.comp_apply, ← hx, map_smul, hz, smul_zero]
  obtain ⟨⟨_, ⟨n, rfl⟩⟩, hn⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers (a * b)) (f := g)).mp h
  refine ⟨n, ?_⟩
  apply IsLocalizedModule.smul_injective f u
  apply IsLocalizedModule.smul_injective f (⟨b ^ n, n, rfl⟩ : Submonoid.powers b)
  change b ^ n • (u.val • (a ^ n • z)) = b ^ n • (u.val • (0 : N))
  change (a * b) ^ n • x = 0 at hn
  rw [smul_comm u.val, hx, smul_zero, smul_zero, ← map_smul, ← map_smul,
    ← mul_smul, mul_comm, ← mul_pow, hn, map_zero]

/-- The compatible family belongs to the image of the diagonal restriction
map. Check membership after clearing denominators on one open at a time. -/
theorem existsUnique_forall_eq_of_span_range_eq_top
    {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} [Finite ι] (g : ι → R) (hg : Ideal.span (Set.range g) = ⊤)
    {Mi : ι → Type*} [∀ i, AddCommGroup (Mi i)] [∀ i, Module R (Mi i)]
    (fi : ∀ i, M →ₗ[R] Mi i) [∀ i, IsLocalizedModule (Submonoid.powers (g i)) (fi i)]
    {Mij : ι → ι → Type*} [∀ i j, AddCommGroup (Mij i j)] [∀ i j, Module R (Mij i j)]
    (fij : ∀ i j, M →ₗ[R] Mij i j) [∀ i j,
      IsLocalizedModule (Submonoid.powers (g i * g j)) (fij i j)]
    (ρ : ∀ i j, Mi i →ₗ[R] Mij i j) (ρ' : ∀ i j, Mi j →ₗ[R] Mij i j)
    (hρ : ∀ i j, (ρ i j).comp (fi i) = fij i j) (hρ' : ∀ i j, (ρ' i j).comp (fi j) = fij i j)
    (m : ∀ i, Mi i) (hm : ∀ i j, ρ i j (m i) = ρ' i j (m j)) :
    ∃! x : M, ∀ i, fi i x = m i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hm' : m ∈ LinearMap.range (LinearMap.pi fi) := by
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hg _ ?_
    rintro ⟨_, i, rfl⟩
    obtain ⟨⟨x, u⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers (g i)) (fi i) (m i)
    obtain ⟨u, ⟨n, rfl⟩⟩ := u
    change g i ^ n • m i = fi i x at hx
    have hz (j : ι) : ρ' i j (fi j x - g i ^ n • m j) = 0 := by
      have h : ρ' i j (fi j x) = ρ i j (fi i x) :=
        DFunLike.congr_fun ((hρ' i j).trans (hρ i j).symm) x
      rw [map_sub, h, ← hx, map_smul, hm, map_smul, sub_self]
    choose e he using fun j => overlap_torsion (g i) (g j) (fi j) (fij i j)
      (ρ' i j) (hρ' i j) _ (hz j)
    let k := Finset.univ.sup e
    refine ⟨k + n, g i ^ k • x, ?_⟩
    funext j
    change fi j (g i ^ k • x) = g i ^ (k + n) • m j
    rw [map_smul, pow_add, mul_smul, ← sub_eq_zero, ← smul_sub]
    have hle : e j ≤ k := Finset.le_sup (Finset.mem_univ j)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, he j, smul_zero]
  obtain ⟨x, hx⟩ := hm'
  refine ⟨x, fun i => congrFun hx i, ?_⟩
  intro y hy
  apply sub_eq_zero.mp
  change y - x ∈ (⊥ : Submodule R M)
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hg _ ?_
  rintro ⟨_, i, rfl⟩
  have h : fi i (y - x) = 0 := by
    rw [map_sub, hy, show fi i x = m i from congrFun hx i, sub_self]
  obtain ⟨⟨_, ⟨n, rfl⟩⟩, hn⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers (g i)) (f := fi i)).mp h
  exact ⟨n, hn⟩

end IsLocalizedModule

open scoped TensorProduct

theorem exteriorPower.exists_linearEquiv_baseChange
    (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    ∃ e : A ⊗[R] (⋀[R]^n M) ≃ₗ[A] ⋀[A]^n (A ⊗[R] M),
      ∀ (a : A) (m : Fin n → M),
        e (a ⊗ₜ exteriorPower.ιMulti R n m) =
          a • exteriorPower.ιMulti A n (fun i => (1 : A) ⊗ₜ[R] m i) :=
  ⟨exteriorPower.baseChangeEquiv R M A n,
    exteriorPower.baseChangeEquiv_tmul_ιMulti⟩

theorem IsLocalizedModule.of_forall_apply_iotaMulti_eq
    {R : Type*} [CommRing R] (S : Submonoid R) (A : Type*) [CommRing A] [Algebra R A]
        [IsLocalization S A]
    {M : Type*} [AddCommGroup M] [Module R M]
    {N : Type*} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : M →ₗ[R] N) [IsLocalizedModule S f] (n : ℕ)
    (F : ⋀[R]^n M →ₗ[R] ⋀[A]^n N)
    (hF : ∀ m : Fin n → M,
      F (exteriorPower.ιMulti R n m) = exteriorPower.ιMulti A n (fun i => f (m i))) :
    IsLocalizedModule S F :=
  IsLocalization.isLocalizedModule_of_exteriorPower A f n S F hF

/-- A non-power has nonzero differential over the finite prime field. -/
theorem KaehlerDifferential.D_ne_zero_of_forall_pow_ne
    {k : Type*} [Field k] (p : ℕ) (hp : p.Prime) [ExpChar k p]
    (c : k) (hc : ∀ b : k, b ^ p ≠ c) :
    KaehlerDifferential.D (⊥ : Subfield k) k c ≠ 0 := by
  have : CharP k p := (expChar_prime_iff k hp).mp inferInstance
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  have : Finite (⊥ : Subfield k) := Finite.of_injective _ (Subfield.botEquivZMod k p).injective
  have : CharP ↥(⊥ : Subfield k) p := Subfield.charP (⊥ : Subfield k) p
  exact mt (KaehlerDifferential.D_eq_zero_iff_exists_pow_eq
    (k := ↥(⊥ : Subfield k)) p c).mp (not_exists.mpr hc)
