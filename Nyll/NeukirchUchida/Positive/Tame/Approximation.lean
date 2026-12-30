/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.LevelConjugation
public import Nyll.NeukirchUchida.Positive.Tame.Decomposition

/-! # Every decomposition element is a limit of power conjugators -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic
open scoped Topology

section Galois

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsGalois K A]

private theorem compact_conjugation (g t : Gal(A/K)) (H : OpenSubgroup Gal(A/K))
    (h : ∀ E : FiniteGaloisIntermediateField K A, ∃ c ∈ H, ∃ q : ℕ,
      ∀ x ∈ E.toIntermediateField, (c * g * t * (c * g)⁻¹) x = (t ^ q) x) :
    ∃ c ∈ H, c * g * t * (c * g)⁻¹ ∈ closure (Set.range fun i : ℕ ↦ t ^ i) := by
  let Z := closure (Set.range fun i : ℕ ↦ t ^ i)
  have : CompactSpace H.toSubgroup := isCompact_iff_compactSpace.mp H.isClosed.isCompact
  have : CompactSpace Z := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let f (x : H.toSubgroup × Z) := x.2.val⁻¹ * (x.1.val * g * t * (x.1.val * g)⁻¹)
  have hf : Continuous f := by
    have hc : Continuous fun x : H.toSubgroup × Z ↦ x.1.val * g :=
      (continuous_subtypeVal.comp continuous_fst).mul continuous_const
    exact (continuous_subtypeVal.comp continuous_snd).inv.mul
      ((hc.mul continuous_const).mul hc.inv)
  have hh (E : FiniteGaloisIntermediateField K A) :
      ∃ u, ∀ x ∈ E.toIntermediateField, f u x = x := by
    obtain ⟨c, hc, q, hq⟩ := h E
    refine ⟨(⟨c, hc⟩, ⟨t ^ q, subset_closure ⟨q, rfl⟩⟩), fun x hx ↦ ?_⟩
    change (t ^ q)⁻¹ ((c * g * t * (c * g)⁻¹) x) = x
    rw [hq x hx, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  obtain ⟨⟨c, z⟩, he⟩ := compact_fixed_levels f hf hh
  have hz : z.val = c.val * g * t * (c.val * g)⁻¹ := inv_mul_eq_one.mp he
  exact ⟨c.val, c.property, hz ▸ z.property⟩

variable {U : ValuationSubring A} {p ℓ : ℕ} [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime]
    [IsAlgClosure K A] [CharP A p]

private theorem conjugate_into_powers (hne : ℓ ≠ p) (g : U.decompositionSubgroup K)
    (t : U.inertiaSubgroup K) (ht : IsPElement ℓ t.val.val)
    (H : OpenSubgroup Gal(A/K)) (htH : t.val.val ∈ H)
    (hgH : g.val * t.val.val * g.val⁻¹ ∈ H) :
    ∃ c ∈ H, c * g.val * t.val.val * (c * g.val)⁻¹ ∈
      closure (Set.range fun i : ℕ ↦ t.val.val ^ i) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  apply compact_conjugation
  intro E
  obtain ⟨c, hc, q, hq⟩ := level_conjugation hne g t ht H htH hgH E
  refine ⟨c.val.val, hc, q, fun x hx ↦ ?_⟩
  have he := levelD_apply E U (c.val * g * t.val * (c.val * g)⁻¹) ⟨x, hx⟩
  rw [hq, levelD_apply] at he
  exact he.symm

/-- The wild correction can be taken in any prescribed neighbourhood
by first raising the primary element to a sufficiently high power. -/
theorem decomposition_limit_galois (hne : ℓ ≠ p) (g : U.decompositionSubgroup K)
    (t : U.inertiaSubgroup K) (ht : IsPElement ℓ t.val.val) (hn : t.val.val ≠ 1)
    (hf : ∀ n : ℕ, Fixes t.val.val (ℓ ^ n)) : PowerLimit g.val t.val.val := by
  have := neZero_cast A ((Nat.coprime_primes hp.out hℓ.out).mpr hne.symm)
  apply mem_closure_iff.mpr
  intro N hN hg
  have hs : (fun c ↦ c * g.val) ⁻¹' N ∈ 𝓝 (1 : Gal(A/K)) :=
    (hN.preimage (continuous_id.mul continuous_const)).mem_nhds
      (show 1 * g.val ∈ N by rw [one_mul]; exact hg)
  obtain ⟨E, hE, he⟩ := (krullTopology_mem_nhds_one_iff K A _).mp hs
  let H : OpenSubgroup Gal(A/K) := ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩
  let J := H.comap (MulAut.conj g.val).toMonoidHom
    ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨n, htH, hgH⟩ := ht (H ⊓ J)
  obtain ⟨c, hc, he'⟩ := conjugate_into_powers hne g (t ^ ℓ ^ n) (ht.pow _) H htH hgH
  refine ⟨_, he hc, ℓ ^ n, primary_power_ne_one ht hn hf n, ?_⟩
  refine closure_mono ?_ he'
  rintro _ ⟨i, rfl⟩
  exact ⟨ℓ ^ n * i, pow_mul _ _ _⟩

end Galois

end Nyll.NeukirchUchida.Positive
