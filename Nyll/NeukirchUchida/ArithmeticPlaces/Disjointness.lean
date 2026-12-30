/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.KummerInterpolation
public import Nyll.NeukirchUchida.ArithmeticPlaces.CyclicElement

/-!
# Disjointness of decomposition groups

If a nonidentity automorphism stabilized two distinct primes then so would
a power admitting a nontrivial Kummer eigenvector. Interpolation forces this
vector to be fixed.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open NumberField MulAction
open scoped Pointwise

variable {A : Type*} [Field A] {P Q : Ideal (𝓞 A)} [P.IsPrime] [Q.IsPrime]

/-- Distinct nonzero primes of the absolute integral closure have disjoint
stabilizers in the absolute Galois group of the rationals. -/
theorem disjoint_stabilizers [CharZero A] [IsAlgClosure ℚ A]
    (hp : P ≠ ⊥) (hq : Q ≠ ⊥) (hne : P ≠ Q) :
    Disjoint (stabilizer Gal(A/ℚ) P) (stabilizer Gal(A/ℚ) Q) := by
  rw [Subgroup.disjoint_def]
  intro σ hP hQ
  by_contra hσ
  obtain ⟨n, p, ζ, u, hp', hζ, hσζ, hn, hu⟩ := exists_moved_radical hσ
  exact hn (fixed_of_stable_primes hp hq hne (pow_mem hP n) (pow_mem hQ n)
    hp' hζ hσζ u hu)

variable (K : Type*) [Field K] [NumberField K] [Algebra K A] [IsAlgClosure K A]

/-- Disjointness over an arbitrary number field. -/
theorem disjoint_stabilizers_numberField (hp : P ≠ ⊥) (hq : Q ≠ ⊥) (hne : P ≠ Q) :
    Disjoint (stabilizer Gal(A/K) P) (stabilizer Gal(A/K) Q) := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : IsAlgClosure ℚ A := isAlgClosure_rat K
  rw [Subgroup.disjoint_def]
  intro σ hP hQ
  have he : σ.restrictScalars ℚ = 1 :=
    Subgroup.disjoint_def.mp (disjoint_stabilizers hp hq hne) hP hQ
  exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun he x

omit [Q.IsPrime] in
/-- A nontrivial subgroup fixing a prime determines that prime, so the
whole normalizer of the subgroup fixes it as well. -/
theorem normalizer_le_stabilizer (hp : P ≠ ⊥) {H : Subgroup Gal(A/K)}
    (hne : H ≠ ⊥) (h : H ≤ stabilizer Gal(A/K) P) :
    Subgroup.normalizer H ≤ stabilizer Gal(A/K) P := by
  intro g hg
  rw [mem_stabilizer_iff]
  by_contra he
  have hgP : g • P ≠ ⊥ := by
    intro he'
    exact hp (by simpa using congrArg (g⁻¹ • ·) he')
  apply hne
  rw [eq_bot_iff]
  intro σ hσ
  apply Subgroup.mem_bot.mpr
  apply Subgroup.disjoint_def.mp (disjoint_stabilizers_numberField K hgP hp he) _ (h hσ)
  have ht : g⁻¹ * σ * g ∈ H := by
    simpa using (Subgroup.mem_normalizer_iff.mp (inv_mem hg) σ).mp hσ
  have hs := mem_stabilizer_iff.mp (h ht)
  rw [mem_stabilizer_iff]
  simpa only [← mul_smul, mul_inv_cancel_left, mul_assoc] using congrArg (g • ·) hs

end Nyll.NeukirchUchida.ArithmeticPlaces
