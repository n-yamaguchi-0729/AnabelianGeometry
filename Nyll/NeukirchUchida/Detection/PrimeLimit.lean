/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Splitting.Restrict
public import Nyll.NeukirchUchida.Detection.Extend
public import Mathlib.RingTheory.Ideal.Int

/-!
# Passing from finite levels to one prime

A fixed nonzero integer in all the chosen primes keeps the limiting
prime above a finite place. The Galois action on each algebraic integer
is locally constant, so stabilizers persist along the limit.
-/

@[expose] public section

open NumberField Filter MulAction
open scoped Pointwise Topology

namespace Nyll.NeukirchUchida.Detection

section Ideal

variable {ι R : Type*} [CommRing R] (l : Ultrafilter ι) (P : ι → Ideal R)

/-- Membership in the limiting ideal is determined one element at a time. -/
def limitIdeal : Ideal R where
  carrier := {x | ∀ᶠ i in (l : Filter ι), x ∈ P i}
  zero_mem' := Eventually.of_forall fun i ↦ (P i).zero_mem
  add_mem' hx hy := (hx.and hy).mono fun i h ↦ (P i).add_mem h.1 h.2
  smul_mem' a _ hx := hx.mono fun i h ↦ (P i).smul_mem a h

theorem limitIdeal_isPrime (hp : ∀ i, (P i).IsPrime) : (limitIdeal l P).IsPrime := by
  refine ⟨?_, fun {x y} h ↦ ?_⟩
  · intro he
    have h : ∀ᶠ i in (l : Filter ι), 1 ∈ P i :=
      show (1 : R) ∈ limitIdeal l P by rw [he]; trivial
    obtain ⟨i, hi⟩ := h.exists
    exact (hp i).ne_top ((Ideal.eq_top_iff_one _).mpr hi)
  · have h' : ∀ᶠ i in (l : Filter ι), x * y ∈ P i := h
    exact Ultrafilter.eventually_or.mp (h'.mono fun i hi ↦ (hp i).mem_or_mem hi)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G R] [TopologicalSpace R] [DiscreteTopology R] [ContinuousSMul G R]

theorem stabilizer_closed (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G R] [ContinuousSMul G R] (I : Ideal R) :
    IsClosed (stabilizer G I : Set G) := by
  have he : (stabilizer G I : Set G) =
      ⋂ x : R, (fun g : G ↦ g⁻¹ • x) ⁻¹' {y | y ∈ I ↔ x ∈ I} := by
    ext g
    simp only [SetLike.mem_coe, mem_stabilizer_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_ofPred_eq, SetLike.ext_iff, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rw [he]
  exact isClosed_iInter fun x ↦ (isClosed_discrete _).preimage (by fun_prop)

theorem stabilizer_limit {f : ι → G} {g : G} (hf : Tendsto f (l : Filter ι) (𝓝 g))
    (h : ∀ i, f i ∈ stabilizer G (P i)) : g ∈ stabilizer G (limitIdeal l P) := by
  rw [mem_stabilizer_iff]
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have hc : Continuous fun u : G ↦ u⁻¹ • x := by fun_prop
  have he : ∀ᶠ i in (l : Filter ι), (f i)⁻¹ • x = g⁻¹ • x :=
    ((hc.tendsto g).comp hf).eventually ((isOpen_discrete {g⁻¹ • x}).mem_nhds rfl)
  apply eventually_congr
  filter_upwards [he] with i hi
  rw [← hi, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, mem_stabilizer_iff.mp (h i)]

end Ideal

variable {A : Type*} [Field A] [CharZero A] [IsGalois ℚ A]

theorem decomposition_closed (P : Ideal (𝓞 A)) :
    IsClosed (stabilizer Gal(A/ℚ) P : Set Gal(A/ℚ)) := by
  let _ : TopologicalSpace (𝓞 A) := ⊥
  have : DiscreteTopology (𝓞 A) := ⟨rfl⟩
  have := Splitting.continuous_on_integers (A := A)
  exact stabilizer_closed _ P

/-- An obstruction at all open levels with common finite support is
detected at a single prime of the algebraic closure. -/
theorem not_boundary_at_prime {p : ℕ} {D : Subgroup Gal(A/ℚ)}
    (hD : IsClosed (D : Set Gal(A/ℚ))) {C : Gal(A/ℚ) → Gal(A/ℚ) → ZMod p}
    (hc : Continuous (Function.uncurry C)) (U : OpenSubgroup Gal(A/ℚ))
    (hU : D ≤ U.toSubgroup) {m : ℤ} (hm : m ≠ 0)
    (h : ∀ V : OpenSubgroup Gal(A/ℚ), D ≤ V.toSubgroup → V ≤ U →
      ∃ P : Ideal (𝓞 A), P.IsPrime ∧ m ∈ P.under ℤ ∧
        ¬ Boundary (fun x y : ↥(V.toSubgroup ⊓ stabilizer Gal(A/ℚ) P) ↦ C x y)) :
    ∃ P : Ideal (𝓞 A), P.IsPrime ∧ P.under ℤ ≠ ⊥ ∧
      ¬ Boundary (fun x y : ↥(D ⊓ stabilizer Gal(A/ℚ) P) ↦ C x y) := by
  let l := Ultrafilter.of (atBot : Filter (OpenSubgroup Gal(A/ℚ)))
  let V := fun W ↦ near D W ⊓ U
  choose P hp hmem hbad using fun W ↦ h (V W) (fun g hg ↦ ⟨le_near D W hg, hU hg⟩) inf_le_right
  let Q := limitIdeal l P
  have hQ : Q.under ℤ ≠ ⊥ := by
    intro he
    have hmem' : m ∈ Q.under ℤ := Eventually.of_forall hmem
    exact hm (Ideal.mem_bot.mp (he ▸ hmem'))
  refine ⟨Q, limitIdeal_isPrime l P hp, hQ, ?_⟩
  refine not_boundary_of_limits l (fun W ↦ (V W).toSubgroup ⊓ stabilizer Gal(A/ℚ) (P W))
    (hD.inter (decomposition_closed Q)) ?_ hc hbad
  intro f hf x hx
  let _ : TopologicalSpace (𝓞 A) := ⊥
  have : DiscreteTopology (𝓞 A) := ⟨rfl⟩
  have := Splitting.continuous_on_integers (A := A)
  exact ⟨limit_mem hD (Ultrafilter.of_le _) hx (Eventually.of_forall fun i ↦ (hf i).1.1),
    stabilizer_limit l P hx (fun i ↦ (hf i).2)⟩

end Nyll.NeukirchUchida.Detection
