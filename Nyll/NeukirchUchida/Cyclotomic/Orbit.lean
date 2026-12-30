/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.Detection

/-!
# Detecting a moved radical by the index of a finite orbit

An open subgroup containing the conjugator supplies a fixed field. If the
orbit length of that field under the conjugated element is divisible by `p`,
the embeddings admit nonzero sums weighted by a primitive `p`-th root. This
provides the radical required to read the cyclotomic exponent.
-/

public section

namespace Nyll.NeukirchUchida.Cyclotomic

open IntermediateField KummerMap

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    {p a m : ℕ} {σ τ : Gal(A/K)} {J : OpenSubgroup Gal(A/K)}

/-- Conjugation permutes the embeddings indexed by powers of `τ`, with the
new index congruent to `a * i` modulo `m`. -/
theorem PowerCongruence.orbit (h : PowerCongruence σ τ a m) (hσ : σ ∈ J) (i : ℕ) :
    ∃ j : ℕ, j ≡ a * i [MOD m] ∧
      ∀ x : fixedField J.toSubgroup, (τ ^ j) x = σ ((τ ^ i) x) := by
  let γ := σ * τ ^ i
  let U := (fun g ↦ γ⁻¹ * g) ⁻¹' (J : Set Gal(A/K))
  have ho : IsOpen U := J.isOpen.preimage (continuous_const.mul continuous_id)
  have hγ : γ ∈ U := by
    change γ⁻¹ * γ ∈ J
    rw [inv_mul_cancel]
    exact J.one_mem
  have he : (σ * τ * σ⁻¹) ^ i * σ = γ := by
    change (MulAut.conj σ τ) ^ i * σ = _
    rw [← map_pow, MulAut.conj_apply, inv_mul_cancel_right]
  have hc : Continuous (fun t : Gal(A/K) ↦ t ^ i * σ) :=
    (continuous_id.pow i).mul continuous_const
  obtain ⟨_, hg, j, hj, rfl⟩ :=
    mem_closure_iff.mp h _ (ho.preimage hc) (show (σ * τ * σ⁻¹) ^ i * σ ∈ U by rwa [he])
  refine ⟨j * i, hj.mul_right i, fun x ↦ ?_⟩
  have hfix : γ⁻¹ * ((τ ^ j) ^ i * σ) ∈ J := hg
  have e := (mem_fixedField_iff _ _).mp x.property _ hfix
  change γ.symm (((τ ^ j) ^ i) (σ x)) = x at e
  rw [(mem_fixedField_iff _ _).mp x.property _ hσ, γ.symm_apply_eq] at e
  rw [pow_mul]
  exact e

private theorem weights_equal [IsGalois K A] (hd : ∀ i : ℕ, τ ^ i ∈ J → p ∣ i)
    {ζ : A} (hζ : ζ ^ p = 1) {i j : ℕ}
    (h : ∀ x : fixedField J.toSubgroup, (τ ^ i) x = (τ ^ j) x) :
    ζ ^ i = ζ ^ j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this (fun x ↦ (h x).symm) (le_of_not_ge hij)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hk : τ ^ k ∈ J.toSubgroup := by
    have he : (fixedField J.toSubgroup).fixingSubgroup = J.toSubgroup :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨J.toSubgroup, J.isClosed⟩
    rw [← he, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h' := h ⟨x, hx⟩
    rw [pow_add, AlgEquiv.mul_apply, (τ ^ i).injective.eq_iff] at h'
    exact h'.symm
  obtain ⟨r, hr⟩ := hd k hk
  rw [pow_add, hr, pow_mul, hζ, one_pow, mul_one]

/-- A purely group-theoretic divisibility test produces a radical fixed by
`σ` and moved by `τ`. -/
theorem PowerCongruence.exists_moved [CharZero K] [IsAlgClosure K A]
    (h : PowerCongruence σ τ 1 p) (hp : p.Prime) (hs : Fixes σ p) (ht : Fixes τ p)
    (hσ : σ ∈ J) (hd : ∀ i : ℕ, τ ^ i ∈ J → p ∣ i) :
    ∃ u : A, σ u = u ∧ τ (u ^ p) = u ^ p ∧ τ u ≠ u := by
  classical
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A p
  let E := fixedField J.toSubgroup
  have : FiniteDimensional K E := finiteDimensional_fixedField_of_isOpen _ J.isOpen
  let ρ (i : ℕ) : E →ₐ[K] A := (τ ^ i).toAlgHom.comp E.val
  let I := Set.range ρ
  let := Fintype.ofFinite I
  let w (t : I) : A := ζ ^ t.property.choose
  have hw (i : ℕ) : w ⟨ρ i, i, rfl⟩ = ζ ^ i :=
    weights_equal hd hζ.pow_eq_one
      (fun x ↦ DFunLike.congr_fun (show ρ _ = ρ i from
        (show ρ i ∈ I from ⟨i, rfl⟩).choose_spec) x)
  obtain ⟨x, hx⟩ := exists_nonzero_weighted_sum w ⟨ρ 0, 0, rfl⟩
    (by rw [hw, pow_zero]; exact one_ne_zero)
  let u := ∑ t : I, w t * t.val x
  have hsu : σ u = 1 * u := by
    apply act_weighted_sum w x σ 1
    rintro ⟨_, i, rfl⟩
    obtain ⟨j, hj, he⟩ := h.orbit hσ i
    refine ⟨⟨ρ j, j, rfl⟩, he, ?_⟩
    rw [hw, hw, map_pow, hs _ hζ.pow_eq_one, one_mul, pow_eq_pow_of_modEq hj hζ.pow_eq_one,
      one_mul]
  have htu : τ u = ζ⁻¹ * u := by
    apply act_weighted_sum w x τ ζ⁻¹
    rintro ⟨_, i, rfl⟩
    refine ⟨⟨ρ (i + 1), _, rfl⟩, fun y ↦ ?_, ?_⟩
    · change (τ ^ (i + 1)) y = τ ((τ ^ i) y)
      rw [pow_succ', AlgEquiv.mul_apply]
    · rw [hw, hw, map_pow, ht _ hζ.pow_eq_one, pow_succ',
        inv_mul_cancel_left₀ (hζ.ne_zero hp.ne_zero)]
  refine ⟨u, hsu.trans (one_mul _), ?_, ?_⟩
  · rw [map_pow, htu, mul_pow, inv_pow, hζ.pow_eq_one, inv_one, one_mul]
  · rw [htu, ne_eq, mul_eq_right₀ hx, inv_eq_one]
    exact hζ.ne_one hp.one_lt

end Nyll.NeukirchUchida.Cyclotomic
