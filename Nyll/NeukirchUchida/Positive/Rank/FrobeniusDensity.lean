/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ResidueLift
public import Nyll.NeukirchUchida.Horizontal.FiniteResidue
public import Nyll.GaloisCohomology.Topology.FrobeniusPowers

/-! # Local approximation by residue Frobenius powers -/

public section

universe u

open IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped Nyll.NeukirchUchida.Horizontal

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {A : Type*} [Field K] [Field A] [Algebra K A]
    {U : ValuationSubring A} {p : ℕ} [Fact p.Prime] [CharP K p]

local notation "R" => ResidueField (U.comap (algebraMap K A))

include p in
/-- At a valuation with finite residue field, any open constraint meeting its
decomposition group admits an element acting on the residue field of the closure
by a nonnegative power of absolute Frobenius. The ground field may be imperfect. -/
theorem exists_residue_frobenius_mem_open [IsAlgClosure K A] [Finite R]
    {O : Set Gal(A/K)} (ho : IsOpen O) (g : U.decompositionSubgroup K) (hg : g.val ∈ O) :
    ∃ h : U.decompositionSubgroup K, h.val ∈ O ∧
      ∃ a : ℕ, ∀ z : ResidueField U, residueAction K U h z = z ^ p ^ a := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  let P := perfectClosure K A
  let S := ResidueField (U.comap (algebraMap P A))
  obtain ⟨e⟩ := residue_perfection_of_finite (K := K) (p := p) (U := U)
  have : Finite S := Finite.of_surjective e e.surjective
  have : CharP P p := charP_of_injective_ringHom (algebraMap K P).injective p
  have : CharP S p := residue_charP (U.comap (algebraMap P A))
  let := Fintype.ofFinite S
  obtain ⟨i, -, hi⟩ := FiniteField.card S p
  let _ : Algebra S (ResidueField U) := Horizontal.residueAlgebra P U
  have : Normal S (ResidueField U) := Horizontal.normal_residueField P U
  let f := perfectionGalois K A
  let T := (fun s : U.decompositionSubgroup P ↦ f s.val) ⁻¹' O
  have ht : IsOpen T := ho.preimage (f.continuous.comp continuous_subtypeVal)
  have ht' : T.Nonempty := by
    refine ⟨⟨f.symm g.val, g.property⟩, ?_⟩
    change f (f.symm g.val) ∈ O
    rwa [f.apply_symm_apply]
  have hd := GaloisCohomology.denseRange_frobenius_pow S (ResidueField U)
  obtain ⟨n, s, hs, he⟩ := hd.exists_mem_open
    ((Horizontal.residueAction_open P U).isOpenMap T ht) (ht'.image _)
  let h : U.decompositionSubgroup K := ⟨f s.val, s.property⟩
  refine ⟨h, hs, (i : ℕ) * n, fun z ↦ ?_⟩
  have hp : Horizontal.residueAction P U s z = z ^ p ^ ((i : ℕ) * n) := by
    rw [he, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, hi, pow_mul]
  obtain ⟨x, rfl⟩ := residue_surjective z
  rw [Horizontal.residueAction_apply] at hp
  change h • residue U x = _
  rw [← ResidueField.residue_smul]
  exact hp

end Nyll.NeukirchUchida.Positive
