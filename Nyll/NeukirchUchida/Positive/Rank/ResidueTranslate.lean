/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ResidueConjugation
public import Nyll.NeukirchUchida.Positive.Rank.PullbackResidue

/-! # Moving equivariant residue maps along conjugate divisors -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open scoped Pointwise Horizontal

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]

/-- Transport between translates of a valuation conjugates the
entire decomposition action on the residue field. -/
theorem residue_translate (g : Gal(A/K)) (U V : ValuationSubring A) (hv : V = g⁻¹ • U) :
    ∃ e : ResidueField V ≃+* ResidueField U,
      (∀ a : A, ∀ hy : g a ∈ U, ∃ hx : a ∈ V, e (residue V ⟨a, hx⟩) = residue U ⟨g a, hy⟩) ∧
      ∀ s : U.decompositionSubgroup K, ∃ t : V.decompositionSubgroup K,
        t.val = g⁻¹ * s.val * g ∧ ∀ z,
          e (Horizontal.residueAction K V t z) = Horizontal.residueAction K U s (e z) := by
  have h : V = U.comap g.toRingEquiv.toRingHom := by
    rw [hv]
    exact SetLike.ext fun _ ↦ ValuationSubring.mem_inv_pointwise_smul_iff
  obtain ⟨e, he⟩ := pullback_residue_equiv g.toRingEquiv U V h
  refine ⟨e, he, fun s ↦ ?_⟩
  have ht : g⁻¹ * s.val * g ∈ V.decompositionSubgroup K := by
    have h₁ : g • g⁻¹ • U = U := smul_inv_smul g U
    have h₂ : s.val • U = U := MulAction.mem_stabilizer_iff.mp s.property
    rw [MulAction.mem_stabilizer_iff, hv, mul_smul, mul_smul, h₁, h₂]
  refine ⟨⟨_, ht⟩, rfl, pullback_residue_commutes (e := g.toRingEquiv) h he s ⟨_, ht⟩ ?_⟩
  intro a
  change g (g.symm (s.val (g a))) = _
  exact g.apply_symm_apply _

/-- A pair of conjugating automorphisms moves an equivariant
residue map at one pair of valuations to an equivariant residue
map at the other pair. -/
theorem residue_translate_pair (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (g : Gal(A/K))
    (U V : ValuationSubring A) (W Z : ValuationSubring B)
    (hv : V = g⁻¹ • U) (hz : Z = (φ g)⁻¹ • W)
    {f : ResidueField Z ≃+* ResidueField V} (hf : RealizesResidue φ V Z f) :
    ∃ (e : ResidueField V ≃+* ResidueField U) (r : ResidueField W ≃+* ResidueField U),
      (∀ a : A, ∀ hy : g a ∈ U, ∃ hx : a ∈ V, e (residue V ⟨a, hx⟩) = residue U ⟨g a, hy⟩) ∧
      (∀ b : B, ∀ hy : φ g b ∈ W, ∃ hx : b ∈ Z,
        e (f (residue Z ⟨b, hx⟩)) = r (residue W ⟨φ g b, hy⟩)) ∧
      ∀ (s : U.decompositionSubgroup K) (t : W.decompositionSubgroup L), t.val = φ s.val →
        ∀ z, r (Horizontal.residueAction L W t z) = Horizontal.residueAction K U s (r z) := by
  obtain ⟨e, he, ha⟩ := residue_translate g U V hv
  obtain ⟨d, hd, hb⟩ := residue_translate (φ g) W Z hz
  refine ⟨e, d.symm.trans (f.trans e), he, fun b h ↦ ?_, fun s t ht z ↦ ?_⟩
  · obtain ⟨h', he'⟩ := hd b h
    exact ⟨h', congrArg (fun y ↦ e (f y)) (d.symm_apply_eq.mpr he'.symm).symm⟩
  obtain ⟨u, hu, hU⟩ := ha s
  obtain ⟨v, hv', hV⟩ := hb t
  have h : v.val = φ u.val := by rw [hv', hu, ht, map_mul, map_mul, map_inv]
  obtain ⟨y, rfl⟩ := d.surjective z
  change e (f (d.symm (Horizontal.residueAction L W t (d y)))) =
    Horizontal.residueAction K U s (e (f (d.symm (d y))))
  rw [← hV, d.symm_apply_apply, d.symm_apply_apply, hf.2 _ _ h, hU]

end Nyll.NeukirchUchida.Positive
