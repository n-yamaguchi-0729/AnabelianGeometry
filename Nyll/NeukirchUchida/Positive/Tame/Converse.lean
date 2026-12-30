/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Expansion
public import Nyll.NeukirchUchida.Positive.Tame.PrincipalUnit
public import Nyll.NeukirchUchida.Positive.Tame.ResiduePerfection

/-! # Recognition of tame elements without assuming perfectness -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic IsLocalRing
open scoped Horizontal

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [CharP K p] {U : ValuationSubring A}

local notation "R₀" => ResidueField (U.comap (algebraMap K A))
local notation "P" => perfectClosure K A
local notation "R₁" => ResidueField (U.comap (algebraMap P A))

/-- Passage to the perfection preserves the inertia condition. -/
theorem inertia_perfection (t : U.decompositionSubgroup K) (ht : t ∈ U.inertiaSubgroup K) :
    (⟨(perfectionGalois K A).symm t.val, t.property⟩ : U.decompositionSubgroup P) ∈
      U.inertiaSubgroup P := by
  rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker, RingEquiv.ext_iff] at ht ⊢
  intro z
  obtain ⟨a, rfl⟩ := residue_surjective z
  change (⟨(perfectionGalois K A).symm t.val, t.property⟩ : U.decompositionSubgroup P) •
      residue U a = residue U a
  have he : t • residue U a = residue U a := ht (residue U a)
  rw [← ResidueField.residue_smul] at he ⊢
  exact he

/-- Every nontrivial pro-ℓ inertia element at a valuation with finite
residue constants admits an expanding conjugator, including when the
ground field is imperfect. -/
theorem exists_inertia_pair (k : Type*) [Field k] [Finite k] [CharP k p]
    [Algebra k R₀] [Finite (algebraicClosure k R₀)] (hne : ℓ ≠ p)
    (t : U.decompositionSubgroup K) (ht : t ∈ U.inertiaSubgroup K)
    (hℓ : IsPElement ℓ t.val) (hn : t.val ≠ 1) :
    ∃ (s : U.decompositionSubgroup K) (q : ℕ), PowerPair ℓ s.val t.val q := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  let : Algebra R₀ R₁ := Horizontal.residueAlgebra K (U.comap (algebraMap P A))
  let := ((algebraMap R₀ R₁).comp (algebraMap k R₀)).toAlgebra
  have : IsScalarTower k R₀ R₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Finite (algebraicClosure k R₁) :=
    finite_constants_of_powers (R := R₀) (p := p) (residue_powers (K := K) U)
  let e := perfectionGalois K A
  let u : U.decompositionSubgroup P := ⟨e.symm t.val, t.property⟩
  have hu : u ∈ U.inertiaSubgroup P := inertia_perfection t ht
  have hu' : u.val ≠ 1 := (map_ne_one_iff e.symm e.symm.injective).mpr hn
  obtain ⟨s, q, hs⟩ := exists_pair_galois k hne u hu (hℓ.map e.symm) hu'
  exact ⟨⟨e s.val, s.property⟩, q, by simpa only [u, e.apply_symm_apply] using hs.map e⟩

/-- In particular, a finite residue field suffices, with no choice of
a base field of constants. -/
theorem exists_pair_of_finite_residue [Finite R₀] (hne : ℓ ≠ p)
    (t : U.decompositionSubgroup K) (ht : t ∈ U.inertiaSubgroup K)
    (hℓ : IsPElement ℓ t.val) (hn : t.val ≠ 1) :
    ∃ (s : U.decompositionSubgroup K) (q : ℕ), PowerPair ℓ s.val t.val q := by
  have : CharP R₀ p := residue_charP (U.comap (algebraMap K A))
  exact exists_inertia_pair (K := K) (U := U) (R₀) hne t ht hℓ hn

end Nyll.NeukirchUchida.Positive
