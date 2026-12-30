/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianPrimeToTateComparison
public import Nyll.AbelianVarieties.Tate.RestrictedComparison
public import Mathlib.Data.Nat.Factors

/-! # Native prime-power multiplication monodromy in characteristic zero -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups

universe u

namespace GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

private def restrictTateIndices {M : Type u} [AddCommGroup M]
    {S T : Submonoid ℕ+} (h : S ≤ T) :
    Multiplicative (RestrictedTateModule M T) →ₜ* Multiplicative (RestrictedTateModule M S) where
  toFun x := Multiplicative.ofAdd
    ⟨fun n => x.toAdd.val ⟨n.val, h n.property⟩, fun n m =>
      x.toAdd.property ⟨n.val, h n.property⟩ ⟨m.val, h m.property⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by
    let (n : ℕ+) := FullTateModule.torsionLevelTopology M n
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    exact RestrictedTateModule.continuous_projection M T ⟨n.val, h n.property⟩

private theorem restrictTateIndices_surjective {M : Type u} [AddCommGroup M]
    {S T : Submonoid ℕ+} (h : S ≤ T) (heq : S = T) :
    Function.Surjective (restrictTateIndices (M := M) h) := by
  subst T
  intro x
  exact ⟨x, rfl⟩

variable (p : ℕ) [Fact p.Prime]

/-- The positive integers supported at p are exactly the powers of p. -/
theorem sigmaTorsionIndices_singleton_prime :
    sigmaTorsionIndices ({p} : Set ℕ) =
      Submonoid.powers (⟨p, (Fact.out : p.Prime).pos⟩ : ℕ+) := by
  ext n
  constructor
  · intro hn
    have h := Nat.eq_prime_pow_of_unique_prime_dvd n.ne_zero
      (p := p) fun {q} hq hqdiv => by
        by_contra hne
        exact hn q hq (by simpa only [Set.mem_singleton_iff] using hne) hqdiv
    refine ⟨(n : ℕ).primeFactorsList.length, ?_⟩
    apply PNat.coe_injective
    exact h.symm
  · rintro ⟨m, rfl⟩ q hq hn hqdiv
    have hqp : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq (Fact.out : p.Prime)).mp (hq.dvd_of_dvd_pow hqdiv)
    exact hn (Set.mem_singleton_iff.mpr hqp)

variable {K : Type u} [Field K] [CharZero K] [IsSepClosed K]
  {A : Scheme.{u}} {f : A ⟶ Spec (.of K)} [IsProper f] [Smooth f]
  (G : RelativeGroupLaw K f) (hc : G.IsCommutative)

omit [IsSepClosed K] in
/-- Every positive multiplication index is invertible in the characteristic-zero field. -/
theorem unitIndex_charZero (n : ℕ+) : IsUnit ((n : ℕ) : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero)

private def toRestrictedPrimePowerTateHom :
    π₁ᵉᵗ((G.one (𝟙 (Spec (.of K)))).val) →ₜ*
      Multiplicative (RestrictedTateModule (G.AlgPoints hc K)
        (Submonoid.powers (⟨p, (Fact.out : p.Prime).pos⟩ : ℕ+))) := by
  let r : Multiplicative (RestrictedTateModule (G.AlgPoints hc K)
      (sigmaTorsionIndices ({p} : Set ℕ))) →ₜ*
      Multiplicative (RestrictedTateModule (G.AlgPoints hc K)
        (Submonoid.powers (⟨p, (Fact.out : p.Prime).pos⟩ : ℕ+))) :=
    restrictTateIndices (M := G.AlgPoints hc K) (sigmaTorsionIndices_singleton_prime p).ge
  let g := toSigmaTateHom G hc ({p} : Set ℕ) (fun n => unitIndex_charZero n.val)
  exact r.comp g

/-- Geometric multiplication monodromy in characteristic zero, with its actual
prime-power Tate module and its inverse-limit topology. -/
@[no_expose] def toPrimePowerTateHom :
    π₁ᵉᵗ((G.one (𝟙 (Spec (.of K)))).val) →ₜ* Multiplicative (TateModule p (G.AlgPoints hc K)) :=
  let e := TateModule.restrictedEquiv ⟨p, (Fact.out : p.Prime).pos⟩
    (G.AlgPoints hc K) (Fact.out : p.Prime).two_le
  let i : Multiplicative (RestrictedTateModule (G.AlgPoints hc K)
      (Submonoid.powers (⟨p, (Fact.out : p.Prime).pos⟩ : ℕ+))) →ₜ*
      Multiplicative (TateModule p (G.AlgPoints hc K)) :=
    ⟨e.symm.toMultiplicative.toMonoidHom,
      (TateModule.restrictedHomeomorph (G.AlgPoints hc K) p).symm.continuous⟩
  i.comp (toRestrictedPrimePowerTateHom p G hc)

/-- Every compatible prime-power torsion family is realized by an element of the
geometric fundamental group in characteristic zero. -/
theorem toPrimePowerTateHom_surjective [GeometricallyConnected f] :
    Function.Surjective (toPrimePowerTateHom p G hc) := by
  let E := TateModule.restrictedEquiv ⟨p, (Fact.out : p.Prime).pos⟩
    (G.AlgPoints hc K) (Fact.out : p.Prime).two_le
  let F := toSigmaTateHom G hc ({p} : Set ℕ) (fun n => unitIndex_charZero n.val)
  have hF : Function.Surjective F := by
    intro x
    exact toSigmaTate_surjective G hc ({p} : Set ℕ) (fun n => unitIndex_charZero n.val) x.toAdd
  have hr : Function.Surjective (toRestrictedPrimePowerTateHom p G hc) := by
    change Function.Surjective (restrictTateIndices (M := G.AlgPoints hc K)
      (sigmaTorsionIndices_singleton_prime p).ge ∘ F)
    exact (restrictTateIndices_surjective (sigmaTorsionIndices_singleton_prime p).ge
      (sigmaTorsionIndices_singleton_prime p).symm).comp hF
  intro x
  obtain ⟨y, hy⟩ := E.symm.surjective x.toAdd
  obtain ⟨a, ha⟩ := hr (Multiplicative.ofAdd y)
  refine ⟨a, ?_⟩
  change Multiplicative.ofAdd (E.symm (toRestrictedPrimePowerTateHom p G hc a).toAdd) = x
  rw [ha]
  exact congrArg Multiplicative.ofAdd hy

/-- The comparison retains every multiplication coordinate of the native
geometric monodromy. -/
theorem toPrimePowerTateHom_proj (a : π₁ᵉᵗ((G.one (𝟙 (Spec (.of K)))).val)) (n : ℕ) :
    TateModule.proj p (G.AlgPoints hc K) n (toPrimePowerTateHom p G hc a).toAdd =
      (monodromy G hc (⟨(⟨p, (Fact.out : p.Prime).pos⟩ : ℕ+) ^ n,
        unitIndex_charZero _⟩ : unitIndices K) a).val := by
  let p₀ : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
  let S := Submonoid.powers p₀
  let M := G.AlgPoints hc K
  let E := TateModule.restrictedEquiv p₀ M (Fact.out : p.Prime).two_le
  let x : Multiplicative (RestrictedTateModule M S) := toRestrictedPrimePowerTateHom p G hc a
  change TateModule.proj p M n (E.symm x.toAdd) = _
  have hEval := TateModule.evaluation_restrictedEquiv p₀ M (Fact.out : p.Prime).two_le
    (E.symm x.toAdd) n
  change RestrictedTateModule.evaluation M S (Submonoid.pow p₀ n) (E (E.symm x.toAdd)) =
    TateModule.proj p M n (E.symm x.toAdd) at hEval
  rw [E.apply_symm_apply] at hEval
  exact hEval.symm.trans rfl

end GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
