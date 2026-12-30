/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.ConstantLifts

/-! # Exclusion of persistent poles using independent residue coordinates -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing IntermediateField

universe w z

theorem dimension_of_coordinates {C : Type w} {D : Type z}
    [Field C] [Field D] [CharZero C] [CharZero D] [Algebra C D] {d : ℕ}
    {x : Fin d → D} (h : AlgebraicIndependent ℚ x) (ha : ∀ i, IsAlgebraic C (x i)) :
    d ≤ Algebra.trdeg ℚ C := by
  let E := algebraicClosure C D
  let y (i) : E := ⟨x i, mem_algebraicClosure_iff.mpr (ha i)⟩
  have hi : AlgebraicIndependent ℚ y :=
    AlgebraicIndependent.of_comp (algebraMap E D).toRatAlgHom h
  have h₁ : (d : Cardinal) ≤ Algebra.trdeg ℚ E := by
    simpa only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero]
      using hi.lift_cardinalMk_le_trdeg
  have h₂ := Cardinal.lift_le.{w}.mpr h₁
  rw [← lift_trdeg_add_eq ℚ C E, trdeg_eq_zero (R := C), Cardinal.lift_zero, add_zero] at h₂
  apply Cardinal.lift_le.{z}.mp
  simpa only [Cardinal.lift_natCast] using h₂

variable {ι K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {d : ℕ} [CharZero L]

/-- Independent coordinates in the residue of the source already use up
the available transcendence degree in the field of relative constants. -/
theorem DivisorMatch.no_parameter {T : ValuationSubring A} (p : DivisorMatch φ T d)
    (F : IntermediateField ℚ L) {t : Fin d → A} (hi : IndependentAt T t)
    (ha : ∀ j, p.algebraicAt F (t j))
    {z : ResidueField p.place} (hz : Transcendental (fiberConstants F p.place) z) : False := by
  let C := fiberConstants F p.place
  let R := ResidueField p.place
  have := p.char
  have : CharZero C := RingHom.charZero (algebraMap C R)
  let := (p.constantsMap F).toAlgebra
  obtain ⟨hc, s, hs, ht⟩ := hi
  have hl : (d : Cardinal) ≤ Algebra.trdeg ℚ C := by
    apply dimension_of_coordinates ht
    intro j
    obtain ⟨hj, he⟩ := ha j
    rw [show s j = ⟨_, hj⟩ from Subtype.ext (hs j)]
    exact he
  have he := trdeg_add_eq ℚ C (A := R)
  have hd : Algebra.trdeg ℚ R = d := p.degree
  have hC := hl.antisymm ((self_le_add_right _ _).trans_eq (he.trans hd))
  rw [← hC, hd] at he
  have he' : Algebra.trdeg C R = 0 := Cardinal.eq_of_add_eq_add_left
    (he.trans (add_zero _).symm) Cardinal.natCast_lt_aleph0
  have := trdeg_eq_zero_iff.mp he'
  exact hz (Algebra.IsAlgebraic.isAlgebraic _)

variable [CharZero K] [IsAlgClosure K A] [IsAlgClosure L B] [Algebra.EssFiniteType ℚ L]

/-- For a generic family having fixed independent residue coordinates,
every target function is integral eventually at the matched places. -/
theorem genericFamily_places {l : Filter ι} {U : ι → ValuationSubring A}
    (P : ∀ i, DivisorMatch φ (U i) d) (hd : Algebra.trdeg ℚ L = ↑(d + 1))
    (hg : GenericFamily l U) {t : Fin d → A} (ht : ∀ᶠ i in l, IndependentAt (U i) t) :
    GenericFamily l (fun i ↦ (P i).place) := by
  intro x
  apply mem_iff_ultrafilter.mpr
  intro u hu
  by_contra hn
  have hp : ∀ᶠ i in u, x ∉ (P i).place := Ultrafilter.eventually_not.mpr hn
  have hg' := hg.mono hu
  obtain ⟨F, hF, hz⟩ := constants_at_pole P hd (hg'.comap (algebraMap K A)).units hp
  have hall : ∀ᶠ i in u, ∀ j, (P i).algebraicAt F (t j) :=
    eventually_all.mpr fun j ↦ specializes_lifts F P hg' hF _
  obtain ⟨i, hi, ha, z, he⟩ := ((ht.filter_mono hu).and (hall.and hz)).exists
  exact (P i).no_parameter F hi ha he

/-- The same assertion holds in the full algebraic closure. -/
theorem genericFamily_matched {l : Filter ι} {U : ι → ValuationSubring A}
    (P : ∀ i, DivisorMatch φ (U i) d) (hd : Algebra.trdeg ℚ L = ↑(d + 1))
    (hg : GenericFamily l U) {t : Fin d → A} (ht : ∀ᶠ i in l, IndependentAt (U i) t) :
    GenericFamily l (fun i ↦ (P i).W) :=
  genericFamily_of_comap (K := L) (genericFamily_places P hd hg ht)

end Nyll.NeukirchUchida.Horizontal
