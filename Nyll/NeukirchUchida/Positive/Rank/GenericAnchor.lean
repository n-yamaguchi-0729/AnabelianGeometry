/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ConstantPowers
public import Nyll.NeukirchUchida.Positive.Rank.PowerSpecialization
public import Nyll.NeukirchUchida.Positive.Rank.PoleExclusion

/-! # Nonconstant functions on a matched family of divisors -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing IntermediateField Module
open scoped Horizontal
open Horizontal (fiberConstants GenericFamily)

variable {ι K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    {U : ι → ValuationSubring A}
    (F : ι → IntermediateField (ZMod p) K)

local notation "V" i:max => (ValuationSubring.comap (U i) (algebraMap K A))
local notation "baseK" i:max => fiberConstants (F i) (V i)

/-- Fixed independent coordinates and a uniform relative gonality
bound on one side force a fixed function on the other side to have
nonconstant reduction along the same ultrafilter. The fields used
in the gonality bound need not be the same on different fibres. -/
theorem exists_aperiodic_matched {l : Ultrafilter ι} (P : ∀ i, DivisorMatch φ (U i) p d)
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 1))
    (hu : GenericFamily l U) (hw : GenericFamily l (fun i ↦ (P i).W))
    {x : Fin d → A} (hx : ∀ᶠ i in l, IndependentAt p (U i) x)
    {m : ℕ} (hg : ∀ᶠ i in l, ∃ z : ResidueField (V i), Transcendental (baseK i) z ∧
      FiniteDimensional (baseK i)⟮z⟯ (ResidueField (V i)) ∧
      finrank (baseK i)⟮z⟯ (ResidueField (V i)) ≤ m) :
    ∃ b : B, ∀ᶠ i in l, AperiodicResidue p (P i).W b := by
  by_contra h
  have h' (b : B) : ∀ᶠ i in l, ¬ AperiodicResidue p (P i).W b :=
    Ultrafilter.eventually_not.mpr (fun hb ↦ h ⟨b, hb⟩)
  let _ := ((algebraMap K A).comp (algebraMap (ZMod p) K)).toAlgebra
  obtain ⟨ℓ, he, hℓ⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hne : ℓ ≠ p := by omega
  have hn := (Nat.coprime_primes (Fact.out (p := p.Prime)) hℓ).mpr hne.symm
  have hp := powers_of_periodic P hd hw h' hne
  let Q := fun i ↦ DivisorMatch.refl (P i).left hd
  have hs (t : K) : ∀ᶠ i in l, (Q i).specializes (F i) t :=
    specializes_of_powers F (fun i ↦ (P i).left) hd hg hℓ.one_lt hn hp t (hu _)
  have ha (a : A) : ∀ᶠ i in l, (Q i).algebraicAt (F i) a := by
    let D := fun i ↦ ↥(baseK i)
    let R := fun i ↦ ResidueField (U i)
    let _ : ∀ i, Algebra (D i) (R i) := fun i ↦ fibreAlgebra (F i) (U i)
    exact Horizontal.algebraic_specialization (R := R) D (fun i ↦ (Q i).e.symm.toRingHom)
      hu hs a
  obtain ⟨i, hi, ⟨z, hz, _⟩, hxi⟩ :=
    (hx.and (hg.and (eventually_all.mpr fun j ↦ ha (x j)))).exists
  exact (Q i).no_parameter (F i) hi hxi hz

end Nyll.NeukirchUchida.Positive
