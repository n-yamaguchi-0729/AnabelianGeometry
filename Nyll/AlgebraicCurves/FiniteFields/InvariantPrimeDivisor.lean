/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FiniteFields.InvariantPrime
public import Nyll.SchemeTheory.FunctionFields.IntegralFibresCurve

/-! # Invariant prime divisors over a finite field -/

public section

universe u v

open IntermediateField

namespace AlgebraicCurve

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    {C : Type v} [CommRing C] [Algebra k C] [Algebra R C]

private theorem mem_map_radical (σ : R ≃ₐ[k] R) (τ : C ≃ₐ[k] C)
    (hc : ∀ x, τ (algebraMap R C x) = algebraMap R C (σ x))
    {I : Ideal R} (hi : ∀ x ∈ I, σ x ∈ I) {y : C} (hy : y ∈ (I.map (algebraMap R C)).radical) :
    τ y ∈ (I.map (algebraMap R C)).radical := by
  let f := algebraMap R C
  have h : I.map f ≤ (I.map f).comap τ.toRingHom := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    change τ (algebraMap R C x) ∈ I.map f
    rw [hc]
    exact Ideal.mem_map_of_mem f (hi x hx)
  obtain ⟨m, hm⟩ := hy
  refine ⟨m, ?_⟩
  rw [← map_pow]
  exact h hm

/-- For a dominant affine morphism to a normal curve with geometrically
irreducible generic fibre, every basic open meets an invariant prime divisor
given by a closed fibre. Only the action on the curve needs to be periodic. -/
theorem exists_invariant_prime_divisor [Finite k] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra.FiniteType k R] [IsDomain C] [Algebra.FiniteType k C]
    [IsScalarTower k R C] [FaithfulSMul R C] (hd : ringKrullDim R = 1)
    (σ : R ≃ₐ[k] R) {n : ℕ} (hn : 0 < n) (hσ : σ ^ n = 1)
    (τ : C ≃ₐ[k] C) (hc : ∀ x, τ (algebraMap R C x) = algebraMap R C (σ x))
    (hgi : ∀ θ : FractionRing C,
      IsSeparable (adjoin k (Set.range (algebraMap R (FractionRing C)))) θ →
      θ ∈ adjoin k (Set.range (algebraMap R (FractionRing C)))) {c : C} (h : c ≠ 0) :
    ∃ P : Ideal C, P.IsPrime ∧ P.height = 1 ∧ c ∉ P ∧ ∀ x, τ x ∈ P ↔ x ∈ P := by
  have : Algebra.FiniteType R C := Algebra.FiniteType.of_restrictScalars_finiteType k R C
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  obtain ⟨a, ha, hp⟩ := Ideal.exists_ne_zero_and_forall_isMaximal_radical_map_isPrime k hgi
  obtain ⟨b, hb, hu⟩ := Ideal.exists_nonzero_forall_map_avoids (R := R) h
  obtain ⟨I, hi, hab, hs⟩ := exists_invariant_maximal_ideal hd σ hn hσ (mul_ne_zero ha hb)
  have hu' := hu I hi.isPrime fun h ↦ hab (I.mul_mem_left _ h)
  have hp' := (hp I hi fun h ↦ hab (I.mul_mem_right _ h)).resolve_left fun e ↦
    hu' (Ideal.le_radical (e.ge (show c ∈ (⊤ : Ideal C) from trivial)))
  refine ⟨_, hp', Ideal.height_one_radical_map_of_curve hd I hi hp', hu', fun x ↦ ⟨?_,
    mem_map_radical σ τ hc (fun r ↦ (hs r).mpr)⟩⟩
  intro hx
  have hc' (r : R) : τ.symm (algebraMap R C r) = algebraMap R C (σ.symm r) := by
    apply τ.injective
    rw [τ.apply_symm_apply, hc, σ.apply_symm_apply]
  have hi' (r : R) (hr : r ∈ I) : σ.symm r ∈ I :=
    (hs _).mp (by rw [σ.apply_symm_apply]; exact hr)
  have hx' := mem_map_radical σ.symm τ.symm hc' hi' hx
  rw [τ.symm_apply_apply] at hx'
  exact hx'

end AlgebraicCurve
