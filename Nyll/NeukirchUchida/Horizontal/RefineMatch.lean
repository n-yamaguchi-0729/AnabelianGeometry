/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.FieldRestriction
public import Nyll.NeukirchUchida.Rigid.Coarsening

/-! # Matching refinements through residue isomorphisms -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing ValuationSubring Rigid
open scoped Pointwise

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {d : ℕ}
    {U S : ValuationSubring A}

/-- Restriction to the ground field commutes with composition of places. -/
theorem residue_refinement_comap (K : Type*) [Field K] [Algebra K A]
    {R : ValuationSubring (ResidueField U)} (hs : S ≤ U)
    (hr : ∀ a : U, (a : A) ∈ S ↔ residue U a ∈ R) :
    Nonempty (ResidueField (S.comap (algebraMap K A)) ≃+*
      ResidueField (R.comap
        (algebraMap (ResidueField (U.comap (algebraMap K A))) (ResidueField U)))) :=
  residue_of_refinement _ (fun _ hx ↦ hs hx) fun a ↦ hr (U.comapHom (algebraMap K A) a)

private theorem decomp_mem {g : Gal(A/K)} (h : g ∈ S.decompositionSubgroup K)
    (a : A) : g a ∈ S ↔ a ∈ S := by
  have he : g⁻¹ • S = S := (S.decompositionSubgroup K).inv_mem h
  change g • a ∈ S ↔ a ∈ S
  rw [← mem_inv_pointwise_smul_iff, he]

private theorem refine_decomposition (p : DivisorMatch φ U d) (hu : IsCoatom U)
    (R : ValuationSubring (ResidueField U))
    (hs : S ≤ U) (hr : ∀ a : U, (a : A) ∈ S ↔ residue U a ∈ R)
    {T : ValuationSubring B} (ht : T ≤ p.W)
    (he : ∀ b : p.W, (b : B) ∈ T ↔ p.e (residue p.W b) ∈ R) :
    ∀ g ∈ S.decompositionSubgroup K, φ g ∈ T.decompositionSubgroup L := by
  intro g hg
  let σ : U.decompositionSubgroup K := ⟨g, decomposition_le hu hs hg⟩
  let τ := p.decomp.equiv σ
  rw [← Subgroup.inv_mem_iff, decompositionSubgroup, MulAction.mem_stabilizer_iff]
  ext x
  rw [mem_inv_pointwise_smul_iff]
  by_cases hx : x ∈ p.W
  · let b : p.W := ⟨x, hx⟩
    refine (he (τ • b)).trans (Iff.trans ?_ (he b).symm)
    change p.e (residueAction L p.W (p.decomp.equiv σ) (residue p.W b)) ∈ R ↔ _
    rw [p.action]
    obtain ⟨a, ha⟩ := residue_surjective (p.e (residue p.W b))
    rw [← ha, residueAction_apply, ← hr, ← hr]
    exact decomp_mem hg _
  exact iff_of_false
    (fun h ↦ hx ((decomp_mem τ.property x).mp (ht h))) (fun h ↦ hx (ht h))

/-- Given a refinement on the left with number field residue, use the
matched residue isomorphism to refine on the right. The base comparison
makes the number field condition automatic on that side too. -/
theorem DivisorMatch.refine (p : DivisorMatch φ U d) (hu : IsCoatom U)
    (R : ValuationSubring (ResidueField U))
    (hs : S ≤ U) (hr : ∀ a : U, (a : A) ∈ S ↔ residue U a ∈ R)
    [NumberField (ResidueField (S.comap (algebraMap K A)))] :
    ∃ Q : Matched φ, Q.U = S ∧ ∀ b : p.W, (b : B) ∈ Q.W ↔ p.e (residue p.W b) ∈ R := by
  let R₀ := R.comap (algebraMap (ResidueField (U.comap (algebraMap K A))) (ResidueField U))
  obtain ⟨e⟩ := residue_refinement_comap K hs hr
  have : NumberField (ResidueField R₀) := NumberField.of_ringEquiv _ _ e
  obtain ⟨T, ht, he, -⟩ := exists_refinement p.W (R.comap p.e.toRingHom)
  have hle : T.comap (algebraMap L B) ≤ p.place := fun _ h ↦ ht h
  obtain ⟨f⟩ := residue_of_refinement (R₀.comap p.base.toRingHom) hle (fun x ↦ by
    change algebraMap L B x ∈ T ↔ algebraMap _ (ResidueField U) (p.base (residue _ x)) ∈ R
    rw [← p.commutes, residue_algebraMap]
    exact he (p.W.comapHom (algebraMap L B) x))
  have := numberField_of_map (ResidueField.map (R₀.comapHom p.base.toRingHom))
  have : NumberField (ResidueField (T.comap (algebraMap L B))) :=
    NumberField.of_ringEquiv _ _ f.symm
  exact ⟨⟨S, T, refine_decomposition p hu R hs hr ht he⟩, rfl, he⟩

end Nyll.NeukirchUchida.Horizontal
