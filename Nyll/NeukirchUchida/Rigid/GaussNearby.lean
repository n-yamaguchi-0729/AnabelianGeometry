/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.GaussSelection
public import Nyll.NeukirchUchida.Rigid.GaussBound

/-! # A uniform bound for the relative gonality of nearby divisors -/

public section

namespace Nyll.NeukirchUchida.Rigid

open IsLocalRing Horizontal IntermediateField Filter Module

variable {L : Type*} [Field L] [CharZero L] [Algebra.EssFiniteType ℚ L]

/-- Near a valuation whose residue field has smaller transcendence degree
than that of a divisor, a single relative curve gives a uniform upper
bound for the gonality of all the residue curves. Only persistence of
poles at the limiting place is needed. -/
theorem eventual_gonality {ι : Type*} {l : Filter ι}
    (W : ValuationSubring L) [CharZero (ResidueField W)] (hn : W ≠ ⊤)
    (hd : Algebra.trdeg ℚ (ResidueField W) + 1 < Algebra.trdeg ℚ L)
    (V : ι → ValuationSubring L) [∀ i, CharZero (ResidueField (V i))]
    (hp : ∀ x : L, x ∉ W → ∀ᶠ i in l, x ∉ V i)
    (hv : ∀ᶠ i in l, Algebra.trdeg ℚ (ResidueField (V i)) + 1 = Algebra.trdeg ℚ L) :
    ∃ F : IntermediateField ℚ L, Algebra.EssFiniteType ℚ F ∧
      Algebra.trdeg ℚ F + 1 = Algebra.trdeg ℚ L ∧ W.comap (algebraMap F L) ≠ ⊤ ∧
      Algebra.IsAlgebraic (ResidueField (W.comap (algebraMap F L))) (ResidueField W) ∧
      ∃ m : ℕ, ∀ᶠ i in l,
        let R := ResidueField (V i)
        let C := algebraicClosure (ResidueField ((V i).comap (algebraMap F L))) R
        ∃ z : R, Transcendental C z ∧ FiniteDimensional C⟮z⟯ R ∧ finrank C⟮z⟯ R ≤ m := by
  obtain ⟨F, hF, ht, ho, ha, t, -, hf⟩ := coefficient_field W hn hd
  obtain ⟨x, -, hx⟩ := Set.not_subset.mp
    (show ¬(⊤ : ValuationSubring F) ≤ W.comap (algebraMap F L) from fun h ↦ ho (top_unique h))
  refine ⟨F, hF, ht, ho, ha, finrank F⟮t⟯ L, ?_⟩
  filter_upwards [hp x hx, hv] with i hi hdeg
  apply residue_gonality (F := F) t (V i) _ (Cardinal.add_one_inj.mp (ht.trans hdeg.symm)).le
  intro he
  exact hi (show x ∈ (V i).comap (algebraMap F L) by rw [he]; exact ValuationSubring.mem_top x)

end Nyll.NeukirchUchida.Rigid
