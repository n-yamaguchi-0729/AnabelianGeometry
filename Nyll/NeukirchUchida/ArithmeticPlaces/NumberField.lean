/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.PrimeTransport
public import Nyll.NeukirchUchida.Outer
public import Nyll.NeukirchUchida.Splitting.Conjugacy

/-!
# Number field reconstruction from the prime stabilizers

Embed both groups as open subgroups of the same rational absolute Galois
group. A simultaneous conjugation there gives the desired isomorphism of
closures, and hence the base isomorphism.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open Filter
open scoped Pointwise

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [NumberField K] [NumberField L] [Algebra K A] [Algebra L B]
    [IsAlgClosure K A] [IsAlgClosure L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- A single conjugating element in the ambient group determines the
isomorphism between the two algebraic closures. -/
theorem existsUnique_of_absolute_conjugacy [CharZero A] [CharZero B] (e : B ≃+* A)
    (h : ∃ g : Gal(A/ℚ), ∀ σ : Gal(A/K),
      absoluteEmbedding L e (φ σ) = g * absoluteEmbedding K (RingEquiv.refl A) σ * g⁻¹) :
    ∃! f : B ≃+* A, (∃ τ : L ≃+* K, ∀ x : L, f (algebraMap L B x) = algebraMap K A (τ x)) ∧
      ∀ (σ : Gal(A/K)) (x : B), φ σ x = f.symm (σ (f x)) := by
  obtain ⟨g, hg⟩ := h
  let f := e.trans g.symm.toRingEquiv
  have hf (σ : Gal(A/K)) (x : B) : φ σ x = f.symm (σ (f x)) := by
    have he := DFunLike.congr_fun (hg σ) (e x)
    rw [absoluteEmbedding_apply, e.symm_apply_apply] at he
    exact e.eq_symm_apply.mpr he
  exact ⟨f, ⟨(existsUnique_baseEquiv φ f hf).exists, hf⟩, fun _ he ↦ realization_unique φ he.2 hf⟩

omit [NumberField K] [NumberField L] [IsAlgClosure K A] [IsAlgClosure L B] in
/-- Every realization respects the prime test, including at the ramified primes. -/
theorem fixesPrimeAbove_of_realization (f : B ≃+* A)
    (hf : ∀ (σ : Gal(A/K)) (x : B), φ σ x = f.symm (σ (f x))) (σ : Gal(A/K)) (n : ℕ) :
    FixesPrimeAbove σ n ↔ FixesPrimeAbove (φ σ) n := by
  refine (fixesPrimeAbove_iff f ?_).symm
  intro x
  rw [hf, f.apply_symm_apply]

/-- It suffices to know which elements fix at least one prime over each
rational prime, for all but finitely many rational primes. -/
theorem existsUnique_of_matching_primes
    (h : ∀ᶠ n : ℕ in cofinite, ∀ σ : Gal(A/K),
      FixesPrimeAbove σ n ↔ FixesPrimeAbove (φ σ) n) :
    ∃! f : B ≃+* A, (∃ τ : L ≃+* K, ∀ x : L, f (algebraMap L B x) = algebraMap K A (τ x)) ∧
      ∀ (σ : Gal(A/K)) (x : B), φ σ x = f.symm (σ (f x)) := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  have : IsAlgClosure ℚ A := isAlgClosure_rat K
  have : IsAlgClosure ℚ B := isAlgClosure_rat L
  let e := (IsAlgClosure.equiv ℚ B A).toRingEquiv
  let i := absoluteEmbedding K (RingEquiv.refl A)
  let j := (absoluteEmbedding L e).comp φ.toMulEquiv.toMonoidHom
  have hi := absoluteEmbedding_isOpenEmbedding K (RingEquiv.refl A)
  have hj := (absoluteEmbedding_isOpenEmbedding L e).comp φ.toHomeomorph.isOpenEmbedding
  apply existsUnique_of_absolute_conjugacy φ e
  apply Splitting.conjugate_of_stabilizers i j hi.isOpenMap hj.isOpenMap hi.continuous hj.continuous
    hi.injective hj.injective
  filter_upwards [h] with n hn σ
  exact (fixesPrimeAbove_absoluteEmbedding (RingEquiv.refl A) σ n).trans
    ((hn σ).trans (fixesPrimeAbove_absoluteEmbedding e (φ σ) n).symm)

/-- Number field reconstruction reduces to preserving unions of decomposition
subgroups over almost every rational prime. -/
theorem pointed_iff_matching_primes : Pointed K L A B ↔
    ∀ φ : Gal(A/K) ≃ₜ* Gal(B/L), ∀ᶠ n : ℕ in cofinite, ∀ σ : Gal(A/K),
      FixesPrimeAbove σ n ↔ FixesPrimeAbove (φ σ) n := by
  refine ⟨fun h ψ ↦ ?_, fun h ψ ↦ existsUnique_of_matching_primes ψ (h ψ)⟩
  obtain ⟨f, ⟨_, hf⟩, _⟩ := h ψ
  exact Eventually.of_forall fun n σ ↦ fixesPrimeAbove_of_realization ψ f hf σ n

end Nyll.NeukirchUchida.ArithmeticPlaces
