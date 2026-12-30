/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.LimitRelation
public import Nyll.NeukirchUchida.Horizontal.DivisorResidue
public import Nyll.NeukirchUchida.Rigid.GaussNearby
public import Nyll.NeukirchUchida.Rigid.GaussPoles
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions

/-! # Uniform gonality near a limiting pole -/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing IntermediateField AlgebraicCurve Module Rigid

variable {ι L : Type*} [Field L]

/-- The relative coefficient field in a reduced fiber. -/
noncomputable abbrev fiberConstants (F : Type*) [Field F] [Algebra F L]
    (V : ValuationSubring L) :=
  algebraicClosure (ResidueField (V.comap (algebraMap F L))) (ResidueField V)

universe u

private theorem algebraic_middle {E D R : Type u} [Field E] [Field D] [Field R]
    [CharZero E] [CharZero R] [Algebra D R] [FinTrdeg ℚ E] (f : E →+* D)
    (ht : Algebra.trdeg ℚ E = Algebra.trdeg ℚ R) : Algebra.IsAlgebraic D R := by
  have : CharZero D := charZero_of_injective_ringHom f.injective
  let : Algebra E D := f.toAlgebra
  have h₁ := trdeg_add_eq ℚ E (A := D)
  have h₂ := trdeg_add_eq ℚ D (A := R)
  have hl : Algebra.trdeg ℚ E ≤ Algebra.trdeg ℚ D :=
    (self_le_add_right _ _).trans_eq h₁
  have hh := hl.antisymm ((self_le_add_right _ _).trans_eq (h₂.trans ht.symm))
  apply trdeg_eq_zero_iff.mp
  exact Cardinal.eq_of_add_eq_add_left (h₂.trans ((ht.symm.trans hh).trans (add_zero _).symm))
    (hh.symm.trans_lt (trdeg_lt_aleph0 ℚ E))

variable [CharZero L] [Algebra.EssFiniteType ℚ L]

omit [Algebra.EssFiniteType ℚ L] in
private theorem limit_algebraic (W : ValuationSubring L) [CharZero (ResidueField W)]
    (F : IntermediateField ℚ L) [Algebra.EssFiniteType ℚ F] [W.valuation.IsTrivialOn F]
    (ht : Algebra.trdeg ℚ F = Algebra.trdeg ℚ (ResidueField W)) :
    Algebra.IsAlgebraic (ResidueField (W.comap (algebraMap F L))) (ResidueField W) := by
  let T := W.comap (algebraMap F L)
  have h (x : F) : x ∈ T := (W.valuation_le_one_iff _).mp
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ x)
  let f := (residue T).comp ((RingHom.id F).codRestrict T h)
  exact algebraic_middle f ht

/-- When the pole persists in a family escaping every finite set of
divisors, choose one coefficient field for both the limiting algebraic
relation and the uniform degree bound in nearby fibers. -/
theorem gonality_at_pole {u : Ultrafilter ι} (V : ι → ValuationSubring L)
    [∀ i, CharZero (ResidueField (V i))]
    (hv : ∀ i, Algebra.trdeg ℚ (ResidueField (V i)) + 1 = Algebra.trdeg ℚ L)
    (he : ∀ W, ∀ᶠ i in u, V i ≠ W) {x : L} (hp : ∀ᶠ i in u, x ∉ V i) :
    ∃ F : IntermediateField ℚ L,
      Algebra.IsAlgebraic (ResidueField ((limitRing u V).comap (algebraMap F L)))
        (ResidueField (limitRing u V)) ∧
      ∃ m : ℕ, ∀ᶠ i in u, ∃ z : ResidueField (V i), Transcendental (fiberConstants F (V i)) z ∧
        FiniteDimensional (fiberConstants F (V i))⟮z⟯ (ResidueField (V i)) ∧
        finrank (fiberConstants F (V i))⟮z⟯ (ResidueField (V i)) ≤ m := by
  let W := limitRing u V
  have hx : x ∉ W := Ultrafilter.eventually_not.mp hp
  have hn : W ≠ ⊤ := fun h ↦ hx (h.symm ▸ ValuationSubring.mem_top x)
  have : CharZero (ResidueField W) := limit_charZero u V
  have hh : Algebra.trdeg ℚ (ResidueField W) + 1 ≤ Algebra.trdeg ℚ L := by
    obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 ℚ L)
    have ht := trdeg_residue_lt W hn
    rw [hd] at ht ⊢
    cases d with
    | zero => rw [Nat.cast_zero] at ht; exact (not_lt_zero ht).elim
    | succ d =>
      rw [Nat.cast_succ, Cardinal.lt_natCast_add_one_iff] at ht
      rw [Nat.cast_succ]
      exact add_le_add_left ht _
  rcases hh.lt_or_eq with h | h
  · obtain ⟨F, -, -, -, ha, m, hm⟩ := eventual_gonality (l := (u : Filter ι)) W hn h V
      (fun _ hz ↦ limit_not_mem hz) (Eventually.of_forall hv)
    exact ⟨F, ha, m, hm⟩
  obtain ⟨F, hf, hd, ht⟩ := residue_presentation W h
  have hf' : Algebra.trdeg ℚ F + 1 = Algebra.trdeg ℚ L := by rw [← hd, trdeg_add_eq]
  have ha := limit_algebraic W F (Cardinal.add_one_inj.mp (hf'.trans h.symm))
  have hx₀ : x ≠ 0 := fun e ↦ hx (e.symm ▸ W.zero_mem)
  have hx' := Valuation.transcendental_of_ne_one F x hx₀
    (fun e ↦ hx ((W.valuation_le_one_iff _).mp e.le))
  have : Algebra.EssFiniteType F L := Algebra.EssFiniteType.of_comp ℚ F L
  obtain ⟨t, -, hf₁, -⟩ := exists_separating_transcendental_of_trdeg_eq_one hd
  have := finiteDimensional_adjoin_of_transcendental t hx'
  refine ⟨F, ha, finrank F⟮x⟯ L, ?_⟩
  have hbad : ∀ᶠ i in u, ∀ T ∈ {T : ValuationSubring L | x ∉ T ∧ T.comap (algebraMap F L) = ⊤},
      V i ≠ T := (eventually_all_finite (finite_poles (F := F) x)).mpr fun T _ ↦ he T
  filter_upwards [hbad, hp] with i hi hxi
  exact residue_gonality (F := F) x (V i) (fun hT ↦ hi _ ⟨hxi, hT⟩ rfl)
    (Cardinal.add_one_inj.mp (hf'.trans (hv i).symm)).le

end Nyll.NeukirchUchida.Horizontal
