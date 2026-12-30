/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.ProP
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Extracting pro-p elements

Take a cluster point of powers with exponents the prime-to-p parts of
factorials. This kills every prime-to-p period in every finite quotient,
while retaining all nontrivial p-power orbits.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open Filter Nyll.NeukirchUchida.Cyclotomic
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {p : ℕ}

/-- A pro-p element can be extracted inside the closure of powers with exponents
prime to p. -/
theorem exists_primary (hp : p.Prime) (x : G) :
    ∃ y : G, IsPElement p y ∧ y ∈ closure {g | ∃ n : ℕ, ¬p ∣ n ∧ x ^ n = g} := by
  let a (n : ℕ) := x ^ (ordCompl[p] (Nat.factorial n))
  let l := Ultrafilter.of (atTop : Filter ℕ)
  let y := (l.map a).lim
  have hy : Tendsto a (l : Filter ℕ) (𝓝 y) := (l.map a).le_nhds_lim
  refine ⟨y, fun U ↦ ?_, isClosed_closure.mem_of_tendsto hy (Eventually.of_forall fun n ↦
    subset_closure ⟨_, Nat.not_dvd_ordCompl hp (Nat.factorial_ne_zero n), rfl⟩)⟩
  have : U.toSubgroup.FiniteIndex := U.finiteIndex_of_finite_quotient
  obtain ⟨m, hm, -, he⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero U.toSubgroup.index_ne_zero x
  refine ⟨m.factorization p, U.isClosed.mem_of_tendsto (hy.pow _) ?_⟩
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  filter_upwards [(eventually_ge_atTop m).filter_mono hl] with n hn
  obtain ⟨j, hj⟩ := Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.dvd_factorial hm hn) p
  unfold a
  rw [← pow_mul, hj, mul_comm _ (p ^ _), ← mul_assoc, Nat.ordProj_mul_ordCompl_eq_self,
    pow_mul]
  exact U.pow_mem he _

/-- Extraction preserves a closed subgroup and avoids any open subgroup where
the original orbit has period divisible by p. -/
theorem exists_primary_outside (hp : p.Prime) {D : Subgroup G} (hc : IsClosed (D : Set G))
    {x : G} (hx : x ∈ D) (J : OpenSubgroup G) (hd : ∀ n : ℕ, x ^ n ∈ J → p ∣ n) :
    ∃ y ∈ D, IsPElement p y ∧ y ∉ J := by
  obtain ⟨y, hy, he⟩ := exists_primary hp x
  refine ⟨y, closure_minimal ?_ hc he, hy, closure_minimal ?_ J.isOpen.isClosed_compl he⟩
  · rintro _ ⟨n, -, rfl⟩
    exact D.pow_mem hx _
  · rintro _ ⟨n, hn, rfl⟩
    exact fun h ↦ hn (hd n h)

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsGalois K A]

/-- If an element is moved in a p-power orbit, some pro-p element in the
same closed subgroup also moves it. -/
theorem exists_primary_moving (hp : p.Prime) {D : Subgroup Gal(A/K)}
    (hc : IsClosed (D : Set Gal(A/K))) {g : Gal(A/K)} (hg : g ∈ D) {x : A} (hm : g x ≠ x)
    {n : ℕ} (he : (g ^ (p ^ n)) x = x) : ∃ t ∈ D, IsPElement p t ∧ t x ≠ x := by
  refine exists_primary_outside hp hc hg
    ⟨MulAction.stabilizer Gal(A/K) x, stabilizer_isOpen_of_isIntegral x⟩ ?_
  intro i hi
  have hd : MulAction.period g x ∣ p ^ n := MulAction.pow_smul_eq_iff_period_dvd.mp he
  have hi' : MulAction.period g x ∣ i := MulAction.pow_smul_eq_iff_period_dvd.mp hi
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hd
  cases j with
  | zero =>
    rw [pow_zero] at hj
    have h' : g ^ 1 • x = x := MulAction.pow_smul_eq_iff_period_dvd.mpr hj.dvd
    rw [pow_one] at h'
    exact False.elim (hm h')
  | succ j =>
    rw [hj, pow_succ] at hi'
    exact (dvd_mul_left p _).trans hi'

end Nyll.NeukirchUchida.Rigid
