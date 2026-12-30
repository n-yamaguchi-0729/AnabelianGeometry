/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Converse
public import Nyll.NeukirchUchida.Positive.Tame.PrincipalUnit

/-! # Commutators of inertia in positive characteristic -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic IsLocalRing
open scoped Topology
open RamificationTheory.HilbertRamification.ValuationSubring

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    {U : ValuationSubring A} {p a : ℕ} [Fact p.Prime] [CharP A p]

private theorem residue_commutator_galois [IsGalois K A] (s : U.decompositionSubgroup K)
    (t : U.inertiaSubgroup K) (hs : ∀ z : ResidueField U, residueAction K U s z = z ^ a) :
    IsPElement p (s.val * t.val.val * s.val⁻¹ * (t.val.val ^ a)⁻¹) := by
  intro H
  obtain ⟨E, hE, hN, he⟩ := (krullTopology_mem_nhds_one_iff_of_normal K A _).mp
    (H.isOpen.mem_nhds H.one_mem)
  have : IsGalois K E := IsGalois.mk
  let F : FiniteGaloisIntermediateField K A := ⟨E⟩
  have : CharP F p := (algebraMap F A).charP (algebraMap F A).injective p
  have := residue_charP (U.comap (algebraMap F A)) (p := p)
  let W := U.comap (algebraMap F A)
  let f := ResidueField.map (U.comapHom (algebraMap F A))
  have hf (z : ResidueField W) : residueAction K W (levelD F U s) z = z ^ a := by
    apply f.injective
    rw [map_pow]
    exact (levelD_reduction F U s z).trans (hs _)
  obtain ⟨m, hm⟩ := finite_residue_commutator (p := p) (levelD F U s) (levelI F U t) hf
  let z := (s * t.val * s⁻¹ * (t.val ^ a)⁻¹) ^ (p ^ m)
  have hz : levelD F U z = 1 := by
    unfold z
    rw [map_pow, map_mul, map_mul, map_mul, map_inv, map_inv, map_pow]
    exact congrArg Subtype.val hm
  refine ⟨m, he ?_⟩
  change z.val ∈ E.fixingSubgroup
  apply (IntermediateField.mem_fixingSubgroup_iff E _).mpr
  intro x hx
  have ha := levelD_apply F U z ⟨x, hx⟩
  rw [hz] at ha
  exact ha.symm

/-- An integer residue exponent determines conjugation on inertia up
to a pro-p element, including over an imperfect field. -/
theorem residue_commutator [IsAlgClosure K A] (s : U.decompositionSubgroup K)
    {t : U.decompositionSubgroup K} (ht : t ∈ U.inertiaSubgroup K)
    (hs : ∀ z : ResidueField U, residueAction K U s z = z ^ a) :
    IsPElement p (s.val * t.val * s.val⁻¹ * (t.val ^ a)⁻¹) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  let e := perfectionGalois K A
  let u : U.decompositionSubgroup (perfectClosure K A) := ⟨e.symm s.val, s.property⟩
  have hh (z : ResidueField U) : residueAction (perfectClosure K A) U u z = z ^ a := by
    obtain ⟨y, rfl⟩ := residue_surjective z
    have h := hs (residue U y)
    change s • residue U y = _ at h
    change u • residue U y = _
    rw [← ResidueField.residue_smul] at h ⊢
    exact h
  have h := residue_commutator_galois (p := p) u ⟨_, inertia_perfection t ht⟩ hh
  have h' := h.map e
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow] at h'
  exact h'

end Nyll.NeukirchUchida.Positive
