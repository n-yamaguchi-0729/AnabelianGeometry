/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ResiduePointed
public import Nyll.NeukirchUchida.Positive.Uniqueness

/-! # The Frobenius ambiguity of divisorial residue maps -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open scoped Horizontal

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {U : ValuationSubring A} {W : ValuationSubring B}

local notation "X" => ResidueField (U.comap (algebraMap K A))

/-- A conjugate pair of decomposition elements still acts by
conjugate automorphisms after passing to residue fields. -/
theorem pullback_residue_commutes {e : B ≃+* A}
    (h : W = U.comap e.toRingHom)
    {r : ResidueField W ≃+* ResidueField U}
    (hr : ∀ b : B, ∀ ha : e b ∈ U, ∃ hb : b ∈ W,
      r (residue W ⟨b, hb⟩) = residue U ⟨e b, ha⟩)
    (s : U.decompositionSubgroup K) (t : W.decompositionSubgroup L)
    (ht : ∀ b, e (t.val b) = s.val (e b)) (z : ResidueField W) :
    r (Horizontal.residueAction L W t z) = Horizontal.residueAction K U s (r z) := by
  have hm (y : W) : e y ∈ U := show (y : B) ∈ U.comap e.toRingHom from h ▸ y.property
  have hc (y : W) : r (residue W y) = residue U ⟨e y, hm y⟩ := (hr y (hm y)).choose_spec
  obtain ⟨y, rfl⟩ := residue_surjective z
  rw [Horizontal.residueAction_apply, hc, hc, Horizontal.residueAction_apply]
  apply congrArg (residue U)
  apply Subtype.ext
  change e (t.val y) = s.val (e y)
  exact ht _

/-- Reduction of a realization at matching valuations intertwines
the two actions on the residue closures. -/
theorem pullback_residue_action {e : B ≃+* A}
    (he : ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b)))
    (h : W = U.comap e.toRingHom)
    {r : ResidueField W ≃+* ResidueField U}
    (hr : ∀ b : B, ∀ ha : e b ∈ U, ∃ hb : b ∈ W,
      r (residue W ⟨b, hb⟩) = residue U ⟨e b, ha⟩)
    (s : U.decompositionSubgroup K) (t : W.decompositionSubgroup L)
    (ht : t.val = φ s.val) (z : ResidueField W) :
    r (Horizontal.residueAction L W t z) = Horizontal.residueAction K U s (r z) := by
  exact pullback_residue_commutes h hr s t (fun b ↦ by rw [ht, he, e.apply_symm_apply]) z

variable [IsAlgClosure K A] [IsAlgClosure L B] {p : ℕ} [Fact p.Prime] [CharP K p] [CharP L p]
    (k : Type*) [Field k] [Finite k]
    [Algebra k (ResidueField (U.comap (algebraMap K A)))]
    [Algebra.EssFiniteType k (ResidueField (U.comap (algebraMap K A)))]
    [Infinite (ResidueField (U.comap (algebraMap K A)))]

include k in
/-- The pointed realization fixes the residue isomorphism up to
a single integral Frobenius power, valid for all residues at once. -/
theorem residue_frobenius_orbit
    (hD : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (hI : ∀ g : Gal(A/K), g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L)
    {f r : ResidueField W ≃+* ResidueField U} (hf : RealizesResidue φ U W f)
    (hr : ∀ (s : U.decompositionSubgroup K) (t : W.decompositionSubgroup L),
      t.val = φ s.val → ∀ z,
        r (Horizontal.residueAction L W t z) = Horizontal.residueAction K U s (r z)) :
    (frobeniusSetoid p (ResidueField W) (ResidueField U)).r f r := by
  have : CharP X p := residue_charP _
  have : CharP k p := (algebraMap k X).charP (algebraMap k X).injective p
  have := (residue_perfection_galois K U p).1
  obtain ⟨ψ, hψ⟩ := residue_groups p hD hI
  refine (realization_iff_frobenius (k := k) (p := p) ψ (e := f) ?_).mp ?_
  · intro g z
    obtain ⟨s, rfl⟩ := absolute_residue_surjective K A U p g
    let t : W.decompositionSubgroup L := ⟨φ s.val, (hD _).mp s.property⟩
    rw [hψ s t rfl]
    exact f.eq_symm_apply.mpr (hf.2 s t rfl z)
  intro g z
  obtain ⟨s, rfl⟩ := absolute_residue_surjective K A U p g
  let t : W.decompositionSubgroup L := ⟨φ s.val, (hD _).mp s.property⟩
  rw [hψ s t rfl]
  exact r.eq_symm_apply.mpr (hr s t rfl z)

end Nyll.NeukirchUchida.Positive
