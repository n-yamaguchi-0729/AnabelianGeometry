/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Approximation
public import Nyll.NeukirchUchida.Positive.Tame.Converse

/-! # A wild-inertia insensitive criterion for decomposition -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {U : ValuationSubring A} {p ℓ q : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [CharP A p]

/-- Inertia in an algebraic closure, with no perfectness assumption. -/
theorem decomposition_limit (hne : ℓ ≠ p) (g : U.decompositionSubgroup K)
    (t : U.decompositionSubgroup K) (hi : t ∈ U.inertiaSubgroup K)
    (ht : IsPElement ℓ t.val) (hn : t.val ≠ 1)
    (hf : ∀ n : ℕ, Fixes t.val (ℓ ^ n)) : PowerLimit g.val t.val := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  let e := perfectionGalois K A
  let s : U.decompositionSubgroup (perfectClosure K A) := ⟨e.symm g.val, g.property⟩
  let u : U.decompositionSubgroup (perfectClosure K A) := ⟨e.symm t.val, t.property⟩
  have hu : u ∈ U.inertiaSubgroup (perfectClosure K A) := inertia_perfection t hi
  have hne' : u.val ≠ 1 := (map_ne_one_iff e.symm e.symm.injective).mpr hn
  have hf' : ∀ n : ℕ, Fixes u.val (ℓ ^ n) := hf
  have h := decomposition_limit_galois hne s ⟨u, hu⟩ (ht.map e.symm) hne' hf'
  exact h.map e

/-- For an expanding pair supported at a rank-one valuation, the
decomposition group is determined by the second element alone. -/
theorem PowerPair.decomposition_iff {σ : Gal(A/K)} {t : U.decompositionSubgroup K}
    (h : PowerPair ℓ σ t.val q) (ho : Odd ℓ) (hne : ℓ ≠ p) (hu : IsCoatom U)
    (hi : t ∈ U.inertiaSubgroup K) (g : Gal(A/K)) :
    g ∈ U.decompositionSubgroup K ↔ PowerLimit g t.val := by
  exact ⟨fun hg ↦ decomposition_limit hne ⟨g, hg⟩ t hi h.primary h.ne_one (h.fixes ho),
    fun hl ↦ hl.mem_decomposition hne h.primary (h.fixes ho) hu t.property⟩

end Nyll.NeukirchUchida.Positive
