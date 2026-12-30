/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.PoleCoefficientField
public import Nyll.NeukirchUchida.Rigid.GaussBound
public import Nyll.NeukirchUchida.Positive.Rank.Divisorial
public import Nyll.NeukirchUchida.Horizontal.LimitGonality

/-! # Uniform relative gonality at a limiting pole in positive characteristic -/

public section

namespace Nyll.NeukirchUchida.Positive

open scoped Horizontal
open IsLocalRing IntermediateField Filter Module
open Horizontal (fiberConstants limitRing)

variable {ι L : Type*} [Field L] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) L]

/-- If a pole persists along distinct prime divisors over a finite
field, a single coefficient field makes the limiting residue extension
algebraic and bounds the relative gonality of the moving residues. -/
theorem gonality_at_pole {u : Ultrafilter ι} (V : ι → ValuationSubring L)
    (hv : ∀ i, IsDivisorial (ZMod p) (V i)) (he : ∀ W, ∀ᶠ i in u, V i ≠ W)
    {x : L} (hp : ∀ᶠ i in u, x ∉ V i) :
    ∃ F : IntermediateField (ZMod p) L,
      Algebra.IsAlgebraic (ResidueField ((limitRing u V).comap (algebraMap F L)))
        (ResidueField (limitRing u V)) ∧
      ∃ m : ℕ, ∀ᶠ i in u, ∃ z : ResidueField (V i), Transcendental (fiberConstants F (V i)) z ∧
        FiniteDimensional (fiberConstants F (V i))⟮z⟯ (ResidueField (V i)) ∧
        finrank (fiberConstants F (V i))⟮z⟯ (ResidueField (V i)) ≤ m := by
  have hx : x ∉ limitRing u V := Ultrafilter.eventually_not.mp hp
  obtain ⟨F, hf, hd, ha, hbad, t, _, ht⟩ := pole_coefficient_field p (limitRing u V) hx
  refine ⟨F, ha, finrank F⟮t⟯ L, ?_⟩
  have havo : ∀ᶠ i in u, ∀ T ∈ {T : ValuationSubring L | x ∉ T ∧ T.comap (algebraMap F L) = ⊤},
      V i ≠ T := (eventually_all_finite hbad).mpr fun T _ ↦ he T
  filter_upwards [havo, hp] with i hi hxi
  obtain ⟨j, _, hh⟩ := (hv i).2
  have hn : (V i).comap (algebraMap F L) ≠ ⊤ := fun h ↦ hi _ ⟨hxi, h⟩ rfl
  have hr := residue_transcendental_prime p F (V i) hn
    (Cardinal.add_one_inj.mp (hd.trans hh.symm)).le
  exact Rigid.residue_gonality_of_transcendental (F := F) t (V i) hr

end Nyll.NeukirchUchida.Positive
