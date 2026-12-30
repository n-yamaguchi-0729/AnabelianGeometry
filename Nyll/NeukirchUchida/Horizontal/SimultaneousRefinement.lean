/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.RefineMatch
public import Nyll.NeukirchUchida.Horizontal.ConjugateSlices

/-! # One arithmetic refinement for finitely many changes of coordinates -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing ValuationSubring

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {d : ℕ}
    (U : ValuationSubring A)

private theorem refine_arithmetic (K : Type*) [Field K] [Algebra K A] [IsGalois K A]
    [CharZero (ResidueField (U.comap (algebraMap K A)))]
    [Algebra.EssFiniteType ℚ (ResidueField (U.comap (algebraMap K A)))]
    {r : Set (ResidueField U)} (hr : r.Finite) :
    ∃ (R : ValuationSubring (ResidueField U)) (S : ValuationSubring A),
      r ⊆ R ∧ S ≤ U ∧ (∀ a : U, (a : A) ∈ S ↔ residue U a ∈ R) ∧
        NumberField (ResidueField (S.comap (algebraMap K A))) := by
  have := normal_residueField K U
  obtain ⟨R, hR, h⟩ := exists_integral_prolongation
    (ResidueField (U.comap (algebraMap K A))) hr
  obtain ⟨S, hs, he, -⟩ := exists_refinement U R
  obtain ⟨e⟩ := residue_refinement_comap K hs he
  exact ⟨R, S, h, hs, he, NumberField.of_ringEquiv _ _ e.symm⟩

variable [CharZero K] [CharZero A] [Algebra.EssFiniteType ℚ K] [IsGalois K A]

local notation "V" => U.comap (algebraMap K A)

/-- Push a finite set of integrality tests from all target divisors
into a single residue field. A single place of this field then gives
the required common source and every matched target. -/
theorem simultaneous_refinement [CharZero (ResidueField V)]
    [Algebra.EssFiniteType ℚ (ResidueField V)]
    (P : ∀ g : Gal(A/ℚ), DivisorMatch φ (U.comap g.toRingEquiv.toRingHom) d)
    (hc : ∀ g : Gal(A/ℚ), IsCoatom (U.comap g.toRingEquiv.toRingHom))
    {s : Set A} (hs : s.Finite) (hs' : s ⊆ U)
    {b : Set B} (hb : b.Finite) {T : Set Gal(A/ℚ)} (hT : T.Finite)
    (hb' : ∀ g ∈ T, b ⊆ (P g).W) :
    ∃ S ≤ U, s ⊆ S ∧ ∀ g ∈ T, ∃ Q : Matched φ,
      Q.U = S.comap g.toRingEquiv.toRingHom ∧ b ⊆ Q.W := by
  let f (g : Gal(A/ℚ)) := g.toRingEquiv.toRingHom
  let e (g : Gal(A/ℚ)) := ResidueField.map (U.comapHom (f g))
  let z (g) := (fun a : (P g).W ↦ e g ((P g).e (residue _ a))) ''
    ((Subtype.val : (P g).W → B) ⁻¹' b)
  have hz (g) : (z g).Finite := (hb.preimage Subtype.val_injective.injOn).image _
  let r := (residue U) '' ((Subtype.val : U → A) ⁻¹' s)
  have hr : r.Finite := (hs.preimage Subtype.val_injective.injOn).image _
  obtain ⟨R, S, h, hle, he, hS⟩ := refine_arithmetic U K
    (hr.union (hT.biUnion (fun g _ ↦ hz g)))
  refine ⟨S, hle, fun x hx ↦ (he ⟨x, hs' hx⟩).mpr (h (Or.inl ⟨_, hx, rfl⟩)), ?_⟩
  intro g hg
  have hN : NumberField (ResidueField ((S.comap (f g)).comap (algebraMap K A))) := by
    rw [ValuationSubring.comap_comap]
    exact numberField_comap K S _
  have hle' : S.comap (f g) ≤ U.comap (f g) := fun _ ha ↦ hle ha
  obtain ⟨Q, hq, hQ⟩ := (P g).refine (hc g) (R.comap (e g)) hle'
    (fun x ↦ he (U.comapHom (f g) x))
  refine ⟨Q, hq, fun x hx ↦ (hQ ⟨x, hb' g hg hx⟩).mpr ?_⟩
  exact h (Or.inr (Set.mem_iUnion₂.mpr ⟨g, hg, ⟨⟨x, hb' g hg hx⟩, hx, rfl⟩⟩))

end Nyll.NeukirchUchida.Horizontal
