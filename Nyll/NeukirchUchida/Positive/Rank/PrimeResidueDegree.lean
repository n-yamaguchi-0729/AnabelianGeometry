/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.RankBound
public import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.IndependentLifts
public import Nyll.NeukirchUchida.Rigid.GaussBase
public import Nyll.NeukirchUchida.Horizontal.ResidueExtension
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Algebra.ZMod

/-! # Coefficient fields at arbitrary valuations over the prime field -/

public section

namespace Nyll.NeukirchUchida.Positive

open scoped Horizontal
open IsLocalRing IntermediateField

universe u

variable {L : Type u} [Field L] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) L]

private theorem coefficient_map (W : ValuationSubring L) :
    ∀ a : ZMod p, algebraMap (ZMod p) L a ∈ W := by
  have := trivial_on_finite (ZMod p) W
  exact fun a ↦ (W.valuation_le_one_iff _).mp
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ a)

/-- Every nontrivial valuation in finite transcendence degree over
the prime field strictly lowers the dimension on reduction. -/
theorem prime_residue_lt [FinTrdeg (ZMod p) L] (W : ValuationSubring L)
    [Algebra (ZMod p) (ResidueField W)] (hn : W ≠ ⊤) :
    Algebra.trdeg (ZMod p) (ResidueField W) < Algebra.trdeg (ZMod p) L := by
  let i := (algebraMap (ZMod p) L).codRestrict W (coefficient_map p W)
  let _ : Algebra (ZMod p) W := i.toAlgebra
  let f : W →ₐ[ZMod p] L := { toRingHom := W.subtype, commutes' _ := rfl }
  have he : (residue W).comp i = algebraMap (ZMod p) (ResidueField W) := RingHom.ext_zmod _ _
  let s : W →ₐ[ZMod p] ResidueField W :=
    { toRingHom := residue W, commutes' := DFunLike.congr_fun he }
  exact ValuationSubring.trdeg_residue_lt_of_compatible (ZMod p) f
    (fun _ ↦ rfl) s (fun _ ↦ rfl) hn

private theorem algebraic_middle_prime {E D R : Type u} [Field E] [Field D] [Field R]
    [Algebra (ZMod p) E] [Algebra (ZMod p) R] [Algebra D R] [FinTrdeg (ZMod p) E]
    (j : E →+* D) (ht : Algebra.trdeg (ZMod p) E = Algebra.trdeg (ZMod p) R) :
    Algebra.IsAlgebraic D R := by
  let _ : Algebra E D := j.toAlgebra
  let _ : Algebra (ZMod p) D := (j.comp (algebraMap (ZMod p) E)).toAlgebra
  have : IsScalarTower (ZMod p) E D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (ZMod p) D R := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have h₁ := trdeg_add_eq (ZMod p) E (A := D)
  have h₂ := trdeg_add_eq (ZMod p) D (A := R)
  have hl : Algebra.trdeg (ZMod p) E ≤ Algebra.trdeg (ZMod p) D :=
    (self_le_add_right _ _).trans_eq h₁
  have hh := hl.antisymm ((self_le_add_right _ _).trans_eq (h₂.trans ht.symm))
  apply trdeg_eq_zero_iff.mp
  exact Cardinal.eq_of_add_eq_add_left (h₂.trans ((ht.symm.trans hh).trans (add_zero _).symm))
    (hh.symm.trans_lt (trdeg_lt_aleph0 (ZMod p) E))

/-- Lift a transcendence basis at an arbitrary nontrivial valuation.
The residue extension is algebraic over the reduction of every
intermediate field containing these lifts. In particular, the same
lifts can be used before and after enlarging the coefficient field. -/
theorem residue_coefficient_field [FinTrdeg (ZMod p) L] (W : ValuationSubring L)
    (hn : W ≠ ⊤) :
    ∃ (M : IntermediateField (ZMod p) L) (_ : Algebra (ZMod p) (ResidueField W)),
      Algebra.EssFiniteType (ZMod p) M ∧
      Algebra.trdeg (ZMod p) M = Algebra.trdeg (ZMod p) (ResidueField W) ∧
      Algebra.trdeg (ZMod p) M < Algebra.trdeg (ZMod p) L ∧ W.valuation.IsTrivialOn M ∧
      ∀ F : IntermediateField (ZMod p) L, M ≤ F →
        Algebra.IsAlgebraic (ResidueField (W.comap (algebraMap F L))) (ResidueField W) := by
  let i := (algebraMap (ZMod p) L).codRestrict W (coefficient_map p W)
  let _ : Algebra (ZMod p) W := i.toAlgebra
  let _ : Algebra (ZMod p) (ResidueField W) := ((residue W).comp i).toAlgebra
  let f : W →ₐ[ZMod p] L := { toRingHom := W.subtype, commutes' _ := rfl }
  let r : W →ₐ[ZMod p] ResidueField W := { toRingHom := residue W, commutes' _ := rfl }
  have ht := prime_residue_lt p W hn
  have : FinTrdeg (ZMod p) (ResidueField W) :=
    finTrdeg_iff_trdeg.mpr (ht.trans (trdeg_lt_aleph0 (ZMod p) L))
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (ZMod p) (ResidueField W)
  have : Finite s := finite_of_isTranscendenceBasis hs
  choose u hu using fun a : s ↦ residue_surjective a.val
  have hi : AlgebraicIndependent (ZMod p) (r ∘ u) := by
    change AlgebraicIndependent (ZMod p) (fun a ↦ residue W (u a))
    simp_rw [hu]
    exact hs.1
  obtain ⟨hU, hv⟩ := ValuationSubring.independent_residue_lifts (ZMod p) f
    (fun _ ↦ rfl) r (fun _ ↦ rfl) hi
  let M := adjoin (ZMod p) (Set.range (f ∘ u))
  have hM : Algebra.EssFiniteType (ZMod p) M :=
    essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_range _))
  have he : Algebra.trdeg (ZMod p) M = Algebra.trdeg (ZMod p) (ResidueField W) :=
    (Rigid.independent_trdeg hU).trans hs.cardinalMk_eq_trdeg
  refine ⟨M, inferInstance, hM, he, he.trans_lt ht, hv, fun F hF ↦ ?_⟩
  let T := W.comap (algebraMap F L)
  have hm (x : M) : inclusion hF x ∈ T := (W.valuation_le_one_iff _).mp
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ x)
  let j := (residue T).comp ((inclusion hF).toRingHom.codRestrict T hm)
  exact algebraic_middle_prime p j he

omit [Algebra (ZMod p) L] in
/-- If the reduction of the total field has dimension at least
that of the coefficient field and the latter is nontrivially valued,
the relative residue extension has positive transcendence degree. -/
theorem residue_transcendental_prime (F : Type u) [Field F] [Algebra (ZMod p) F]
    [FinTrdeg (ZMod p) F] [Algebra F L] (V : ValuationSubring L)
    [Algebra (ZMod p) (ResidueField V)] (hn : V.comap (algebraMap F L) ≠ ⊤)
    (ht : Algebra.trdeg (ZMod p) F ≤ Algebra.trdeg (ZMod p) (ResidueField V)) :
    ¬ Algebra.IsAlgebraic (ResidueField (V.comap (algebraMap F L))) (ResidueField V) := by
  intro h
  let T := V.comap (algebraMap F L)
  let i := (algebraMap (ZMod p) F).codRestrict T (coefficient_map p T)
  let _ : Algebra (ZMod p) (ResidueField T) := ((residue T).comp i).toAlgebra
  have : IsScalarTower (ZMod p) (ResidueField T) (ResidueField V) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have he := trdeg_add_eq (ZMod p) (ResidueField T) (A := ResidueField V)
  rw [trdeg_eq_zero (R := ResidueField T), add_zero] at he
  exact (prime_residue_lt p T hn).not_ge (ht.trans_eq he.symm)

end Nyll.NeukirchUchida.Positive
