/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.PerfectionGalois
public import Nyll.NeukirchUchida.Positive.Centralizer
public import Nyll.NeukirchUchida.OpenTranslation

/-! # Descent from an open subgroup despite the Frobenius ambiguity -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField Polynomial

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B ≃+* A)

private theorem iterate_relation (g : Gal(A/K)) {s t : ℕ}
    (h : ∀ b : B, g (e b) ^ s = e (φ g b) ^ t) (n : ℕ) (b : B) :
    (g ^ n) (e b) ^ (s ^ n) = e (φ (g ^ n) b) ^ (t ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, map_one, AlgEquiv.one_apply, AlgEquiv.one_apply]
  | succ n ih =>
    rw [pow_succ' g, AlgEquiv.mul_apply, pow_succ s, pow_mul, ← map_pow g, ih, map_pow,
      pow_right_comm, h, map_mul, AlgEquiv.mul_apply, pow_succ' t, pow_mul]

private theorem equal_exponents [Infinite A] (g : Gal(A/K)) {s t n : ℕ} (hn : 0 < n)
    (h : ∀ b : B, g (e b) ^ s = e (φ g b) ^ t)
    (he : ∀ b : B, e (φ (g ^ n) b) = (g ^ n) (e b)) : s = t := by
  have heq : (X : A[X]) ^ (s ^ n) = X ^ (t ^ n) := by
    apply Polynomial.funext
    intro x
    obtain ⟨z, rfl⟩ := (g ^ n).surjective x
    obtain ⟨b, rfl⟩ := e.surjective z
    rw [eval_pow, eval_pow, eval_X, iterate_relation φ e g h, he]
  apply Nat.pow_left_injective hn.ne'
  simpa only [natDegree_X_pow] using congrArg natDegree heq

variable {k : Type*} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    [Algebra k K] [Algebra.EssFiniteType k K] [Infinite K] [IsAlgClosure K A]

include k p in
/-- Centralizing an open subgroup already forces an integral power of Frobenius.
The intermediate field is taken from a Krull neighborhood, not the potentially
infinite purely inseparable part of its fixed field. -/
theorem centralizer_open (U : OpenSubgroup Gal(A/K)) (σ : A ≃+* A)
    (h : ∀ g ∈ U, ∀ x : A, σ (g x) = g (σ x)) :
    ∃ i j : ℕ, ∀ x : A, σ x ^ p ^ i = x ^ p ^ j := by
  obtain ⟨F, hF, hf⟩ := (krullTopology_mem_nhds_one_iff K A _).mp (U.isOpen.mem_nhds U.one_mem)
  let := ((algebraMap K F).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := Algebra.EssFiniteType.comp k K F
  have : Infinite F := Infinite.of_injective _ (algebraMap K F).injective
  have : IsAlgClosure F A := ⟨IsAlgClosure.isAlgClosed K,
    Algebra.IsAlgebraic.tower_top (K := K) F⟩
  apply centralizer_frobenius (k := k) (K := F)
  intro g
  exact h (g.restrictScalars K) (hf ((mem_fixingSubgroup_iff _ _).mpr fun x hx ↦
    g.commutes (⟨x, hx⟩ : F)))

include k p in
/-- A lift realizing the isomorphism over one open subgroup realizes it everywhere.
An apparent Frobenius discrepancy for `g` iterates to zero for a positive power of `g`,
so the discrepancy itself vanishes. No normality assumption is needed. -/
theorem realization_of_open (U : OpenSubgroup Gal(A/K))
    (he : ∀ g ∈ U, ∀ b : B, φ g b = e.symm (g (e b))) (g : Gal(A/K)) (b : B) :
    φ g b = e.symm (g (e b)) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have := closure_perfection K A
  have : CompactSpace Gal(A/K) := (perfectionGalois K A).toHomeomorph.compactSpace
  obtain ⟨J, σ, hc, hσ⟩ := translate_centralizes φ e U he g
  obtain ⟨i, j, hij⟩ := centralizer_open (k := k) (p := p) J σ hc
  have hr (y : B) : g (e y) ^ p ^ i = e (φ g y) ^ p ^ j := by
    rw [← hσ, hij]
  obtain ⟨n, hn, -, hg⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := U.toSubgroup)) g
  have hij' := equal_exponents φ e g hn hr (fun y ↦ e.eq_symm_apply.mp (he _ hg y))
  apply e.eq_symm_apply.mpr
  apply iterateFrobenius_inj A p i
  rw [iterateFrobenius_def, iterateFrobenius_def, hr, hij']

end Nyll.NeukirchUchida.Positive
