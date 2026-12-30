/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.ResidueAction

/-!
# Finite tests for an element fixed by inertia

A finite list of elements integral at all conjugate places suffices to
distinguish the conjugates of an inertia-fixed element by their reductions.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing ValuationSubring

/-- A weighted sum of characters is nonzero if the weights in one fiber
are all one, in characteristic zero. -/
theorem exists_nonzero_character_sum {ι R k : Type*} [Fintype ι] [Monoid R]
    [Field k] [CharZero k] (f : ι → R →* k) (w : ι → k) (j : ι)
    (hw : ∀ i, f i = f j → w i = 1) : ∃ x, ∑ i, w i * f i x ≠ 0 := by
  classical
  let s := Finset.univ.image f
  let c (g : R →* k) := ∑ i with f i = g, w i
  have hs (i : ι) (_ : i ∈ Finset.univ) : f i ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  by_contra! h
  have hz : ∑ g ∈ s, c g • (g : R → k) = 0 := by
    funext x
    rw [Finset.sum_apply, Pi.zero_apply, ← h x,
      ← Finset.sum_fiberwise_of_maps_to hs (fun i ↦ w i * f i x)]
    apply Finset.sum_congr rfl
    intro g _
    rw [Pi.smul_apply, smul_eq_mul]
    unfold c
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  have hc := linearIndependent_iff'.mp (linearIndependent_monoidHom R k) s c hz (f j)
    (hs j (Finset.mem_univ j))
  let t := Finset.univ.filter (fun i ↦ f i = f j)
  have ht : t.Nonempty := ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, and_self, t]⟩
  have ht' : c (f j) = (t.card : k) := by
    calc
      _ = ∑ _i ∈ t, (1 : k) :=
        Finset.sum_congr rfl fun i hi ↦ hw _ (Finset.mem_filter.mp hi).2
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ht).ne') (ht'.symm.trans hc)

variable (K : Type*) {A : Type*} [Field K] [Field A] [Algebra K A] [IsGalois K A]
    (U : ValuationSubring A)

local notation "R" => integralConjugates K U
local notation "r" => reduceConjugates K U

/-- An element fixing all reduced integral conjugates belongs to inertia. -/
theorem inertia_of_preserves_reduction (g : Gal(A/K)) (h : ∀ a : R, r (g • a) = r a) :
    ∃ t : U.decompositionSubgroup K, t.val = g ∧ t ∈ U.inertiaSubgroup K := by
  have hg := decomposition_of_preserves_reduction K U g fun a ha ↦ (h a).trans_ne ha
  refine ⟨⟨g, hg⟩, rfl, ?_⟩
  rw [← residueAction_ker, MonoidHom.mem_ker, AlgEquiv.ext_iff]
  intro a
  obtain ⟨u, rfl⟩ := (residueQuotientEquiv K U).surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective u
  exact h b

/-- Every algebraic element fixed by inertia has finitely many residue
tests forcing an automorphism to fix the element. -/
theorem finite_inertia_tests (x : A)
    (h : ∀ g ∈ U.inertiaSubgroup K, g.val x = x) :
    ∃ s : Finset R, ∀ g : Gal(A/K), (∀ b ∈ s, r (g • b) = r b) → g x = x := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let S (b : R) := {g : Gal(A/K) | r (g • b) ≠ r b}
  have hs (b : R) : IsOpen (S b) :=
    (isOpen_discrete {a : R | r a ≠ r b}).preimage (continuous_id.smul continuous_const)
  have ht : IsCompact {g : Gal(A/K) | g x ≠ x} :=
    (stabilizer_isOpen_of_isIntegral (K := K) x).isClosed_compl.isCompact
  have ht' : {g : Gal(A/K) | g x ≠ x} ⊆ ⋃ b, S b := by
    intro g hg
    by_contra hn
    have hfix (a : R) : r (g • a) = r a := by
      by_contra ha
      exact hn (Set.mem_iUnion.mpr ⟨a, ha⟩)
    obtain ⟨t, rfl, hti⟩ := inertia_of_preserves_reduction K U g hfix
    exact hg (h t hti)
  obtain ⟨s, hsub⟩ := ht.elim_finite_subcover _ hs ht'
  refine ⟨s, fun g hg ↦ ?_⟩
  by_contra hn
  obtain ⟨b, hb, hne⟩ := Set.mem_iUnion₂.mp (hsub hn)
  exact hne (hg b hb)

end Nyll.NeukirchUchida.Horizontal
