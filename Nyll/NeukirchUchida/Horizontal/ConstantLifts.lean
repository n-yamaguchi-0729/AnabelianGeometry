/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.ConstantRatios
public import Nyll.NeukirchUchida.Horizontal.GenericFamily

/-! # Algebraicity over the constants persists on lifting to the closure -/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing ValuationSubring IntermediateField Module

variable {ι K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {d : ℕ}
    {U : ι → ValuationSubring A} {u : Ultrafilter ι}

variable [CharZero L] (F : IntermediateField ℚ L)

/-- The inclusion of the constants on the target side in the source
residue closure, via the matched isomorphism on the base residues. -/
noncomputable def DivisorMatch.constantsMap {T : ValuationSubring A} (p : DivisorMatch φ T d) :
    fiberConstants F p.place →+* ResidueField T :=
  (algebraMap (ResidueField (T.comap (algebraMap K A))) (ResidueField T)).comp
    (p.base.toRingHom.comp (algebraMap (fiberConstants F p.place) (ResidueField p.place)))

/-- Having residue algebraic over the relative constants, now for an
element in the algebraic closure. -/
def DivisorMatch.algebraicAt {T : ValuationSubring A} (p : DivisorMatch φ T d) (x : A) : Prop :=
  letI := (p.constantsMap F).toAlgebra
  ∃ hx : x ∈ T, IsAlgebraic (fiberConstants F p.place) (residue T ⟨x, hx⟩)

variable [Algebra.IsAlgebraic K A]

/-- The coefficients in one finite relation suffice. At least one of
them stays a unit on the generic family. -/
theorem specializes_lifts (P : ∀ i, DivisorMatch φ (U i) d)
    (hg : GenericFamily u U)
    (h : ∀ t : K, ∀ᶠ i in u, (P i).specializes F t)
    (x : A) : ∀ᶠ i in u, (P i).algebraicAt F x := by
  obtain ⟨n, a, ⟨j, hj⟩, ha⟩ := finite_relation.mp (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
  have hc : ∀ᶠ i in u, ∀ k, (P i).specializes F (a k) := eventually_all.mpr fun _ ↦ h _
  have hu := (hg.comap (algebraMap K A)).units (Units.mk0 _ hj)
  filter_upwards [hg x, hc, hu] with i hi hc hu
  let V := (U i).comap (algebraMap K A)
  unfold DivisorMatch.specializes at hc
  choose ht hb using hc
  let b (k) : V := ⟨a k, ht k⟩
  let c (k) : fiberConstants F (P i).place :=
    ⟨(P i).base.symm (residue V (b k)), hb k⟩
  let := ((P i).constantsMap F).toAlgebra
  refine ⟨hi, finite_relation.mpr ⟨n, c, ⟨j, ?_⟩, ?_⟩⟩
  · apply mt (congrArg Subtype.val)
    change (P i).base.symm (residue V (b j)) ≠ 0
    exact (map_ne_zero _).mpr ((residue_ne_zero_iff_isUnit _).mpr
      ((V.valuation_eq_one_iff (b j)).mpr ((V.mem_unitGroup_iff _).mp hu)))
  have he (k) : algebraMap (fiberConstants F (P i).place) (ResidueField (U i)) (c k) =
      algebraMap (ResidueField V) (ResidueField (U i)) (residue V (b k)) :=
    congrArg _ ((P i).base.apply_symm_apply _)
  simp_rw [he]
  apply (reduction_sum K (U i) b ⟨x, hi⟩).mpr
  change (∑ k, algebraMap K A (a k) * x ^ k.val) ∈ (U i).nonunits
  rw [ha, (U i).mem_nonunits_iff, map_zero]
  exact zero_lt_one

end Nyll.NeukirchUchida.Horizontal
