/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ConstantLifts
public import Nyll.NeukirchUchida.Positive.Rank.ConstantRatios
public import Nyll.NeukirchUchida.Positive.Rank.CoordinateDimension

/-! # Excluding persistent poles in positive characteristic -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing IntermediateField
open scoped Horizontal
open Horizontal (fiberConstants GenericFamily genericFamily_of_comap)

variable {ι K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {p d : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]

/-- On a matched divisor, a tuple of independent reductions
exhausts the dimension of any field of relative constants over
which all the transported residues are algebraic. -/
theorem DivisorMatch.no_parameter {T : ValuationSubring A} (P : DivisorMatch φ T p d)
    (F : IntermediateField (ZMod p) L)
    {t : Fin d → A} (hi : IndependentAt p T t) (ha : ∀ j, P.algebraicAt F (t j))
    {z : ResidueField P.place} (hz : Transcendental (fiberConstants F P.place) z) : False := by
  let C := fiberConstants F P.place
  let R := ResidueField P.place
  let _ : Algebra C (ResidueField P.W) :=
    ((algebraMap R (ResidueField P.W)).comp (algebraMap C R)).toAlgebra
  obtain ⟨j, _, he⟩ := P.right.residue P.degree
  exact hi.no_parameter R C he P.e ha hz

variable [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]

/-- A generic family with fixed independent coordinates stays
generic on passing to the matched ground-field divisors. -/
theorem genericFamily_places {l : Filter ι} {U : ι → ValuationSubring A}
    (P : ∀ i, DivisorMatch φ (U i) p d)
    (hg : GenericFamily l U) {t : Fin d → A} (ht : ∀ᶠ i in l, IndependentAt p (U i) t) :
    GenericFamily l (fun i ↦ (P i).place) := by
  intro x
  apply mem_iff_ultrafilter.mpr
  intro u hu
  by_contra hn
  have hp : ∀ᶠ i in u, x ∉ (P i).place := Ultrafilter.eventually_not.mpr hn
  have hg' := hg.mono hu
  obtain ⟨F, hF, hz⟩ := constants_at_pole p P (hg'.comap (algebraMap K A)).units hp
  have hall : ∀ᶠ i in u, ∀ j, (P i).algebraicAt F (t j) :=
    eventually_all.mpr fun j ↦ specializes_lifts F P hg' hF _
  obtain ⟨i, hi, ha, z, he⟩ := ((ht.filter_mono hu).and (hall.and hz)).exists
  exact (P i).no_parameter F hi ha he

/-- Genericity also holds on the matched prolongations to the
whole algebraic closure. -/
theorem genericFamily_matched {l : Filter ι} {U : ι → ValuationSubring A}
    (P : ∀ i, DivisorMatch φ (U i) p d)
    (hg : GenericFamily l U) {t : Fin d → A} (ht : ∀ᶠ i in l, IndependentAt p (U i) t) :
    GenericFamily l (fun i ↦ (P i).W) :=
  genericFamily_of_comap (K := L) (genericFamily_places P hg ht)

end Nyll.NeukirchUchida.Positive
