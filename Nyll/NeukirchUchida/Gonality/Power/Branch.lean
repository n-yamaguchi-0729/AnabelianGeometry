/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Power.Family
public import Nyll.AlgebraicCurves.Places.Ramification.StabilizerEvaluation
public import Nyll.NeukirchUchida.Gonality.Coordinate

/-! # Branch indices and elementary automorphisms of radical covers -/

@[expose] public section

universe u

open AlgebraicCurve IntermediateField Module

namespace Nyll.NeukirchUchida.Gonality

namespace KummerFamily

attribute [local instance] Place.galoisPlaceAction

variable {k : Type u} {F M ι : Type*} [Field k] [Field F] [Field M]
    [Algebra k F] [Algebra k M] [Algebra F M] [IsScalarTower k F M] {n : ℕ}
    (r : KummerFamily k F M ι n)

/-- An automorphism that can only move one prescribed radical. -/
def Single (i : ι) (g : Gal(M/F)) : Prop := ∀ j, j ≠ i → g (r.y j) = r.y j

variable [IsAlgClosed k] [IsGalois F M] [FiniteDimensional F M] [IsCurveOver k M]
    {w : Place k M} {i : ι}

omit [IsGalois F M] [FiniteDimensional F M] in
/-- The stabilizer over one branch moves no other coordinate. -/
theorem single_of_mem_stabilizer (hw : 0 < w.ord (r.parameter i))
    (g : MulAction.stabilizer Gal(M/F) w) : r.Single i g.val := by
  intro j hji
  exact Place.fixed_of_mem_stabilizer_of_pow
    (w.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed w))
    g.property (r.y_ne j) (r.ord_other hw hji) (zero_lt_one.trans r.gt) (r.pow_apply g.val j)

/-- At a branch value the order of the parameter is precisely the
radical exponent. The stabilizer realizes every possible conjugate
of the corresponding radical. -/
theorem branch (hw : 0 < w.ord (r.parameter i)) :
    w.ord (r.parameter i) = n ∧ Nat.card (MulAction.stabilizer Gal(M/F) w) = n ∧
      ∀ g : Gal(M/F), ∃ h : MulAction.stabilizer Gal(M/F) w, h.val (r.y i) = g (r.y i) := by
  classical
  let H := MulAction.stabilizer Gal(M/F) w
  have hp : 0 < n := zero_lt_one.trans r.gt
  have hl : (n : ℤ) ≤ w.ord (r.parameter i) := by
    apply Int.le_of_dvd hw
    exact ⟨_, (r.ord_pow w i).symm⟩
  have hu : w.ord (r.parameter i) ≤ Nat.card H := by
    rw [show Nat.card H = w.ramificationIndex F from
      Place.card_galois_stabilizer_eq_ramificationIndex_of_deg_eq_one w
        (IsCurveOver.deg_eq_one_of_isAlgClosed w)]
    obtain ⟨t, ht⟩ := (w.restrict F).exists_ord_eq_one
    have h := ord_dvd w r.gen hw t
    rw [w.ord_restrict (F := F) t, ht, mul_one] at h
    exact Int.le_of_dvd (Nat.cast_pos.mpr w.ramificationIndex_pos) h
  let roots := Polynomial.nthRoots n (r.y i ^ n)
  let image : Gal(M/F) → roots.toFinset := fun g ↦
    ⟨g (r.y i), Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hp).mpr (r.pow_apply g i))⟩
  let f (g : H) := image g.val
  have hf : Function.Injective f := by
    intro g h hgh
    apply Subtype.ext
    apply r.ext_aut
    intro j
    by_cases hj : j = i
    · subst j
      exact congrArg Subtype.val hgh
    exact (r.single_of_mem_stabilizer hw g j hj).trans
      (r.single_of_mem_stabilizer hw h j hj).symm
  have hle : Nat.card roots.toFinset ≤ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n _)
  have hb := Nat.card_le_card_of_injective f hf
  have he : n ≤ Nat.card H := by exact_mod_cast hl.trans hu
  refine ⟨by omega, (hb.trans hle).antisymm he, fun g ↦ ?_⟩
  obtain ⟨h, hh⟩ := (hf.bijective_of_nat_card_le (hle.trans he)).2 (image g)
  exact ⟨h, congrArg Subtype.val hh⟩

/-- Moving just one radical stabilizes every place over its branch
value, including places chosen independently of the automorphism. -/
theorem mem_stabilizer_of_single (hw : 0 < w.ord (r.parameter i))
    {g : Gal(M/F)} (hg : r.Single i g) : g ∈ MulAction.stabilizer Gal(M/F) w := by
  obtain ⟨h, hh⟩ := (r.branch hw).2.2 g
  have he : g = h.val := by
    apply r.ext_aut
    intro j
    by_cases hj : j = i
    · subst j; exact hh.symm
    exact (hg j hj).trans (r.single_of_mem_stabilizer hw h j hj).symm
  exact he.symm ▸ h.property

variable [FiniteDimensional k (LSpace (0 : Divisor k M))]

omit [IsAlgClosed k] [IsGalois F M] in
/-- Every finite branch point has total multiplicity the covering degree. -/
theorem parameter_height (i : ι) : height k (r.parameter i) = finrank F M := by
  rw [parameter, map_sub, ← IsScalarTower.algebraMap_apply, height_translate,
    height_parameter r.trans r.gen]

omit [IsAlgClosed k] [IsGalois F M] in
/-- Every member of the family supplies a branch place. -/
theorem exists_branch (i : ι) : ∃ w : Place k M, 0 < w.ord (r.parameter i) :=
  exists_zero_of_height_pos (r.parameter_ne i)
    (by rw [r.parameter_height, Nat.cast_pos]; exact finrank_pos)

/-- Each radical can be moved without moving any other radical. -/
theorem exists_single (i : ι) : ∃ g : Gal(M/F), r.Single i g ∧ g (r.y i) ≠ r.y i := by
  obtain ⟨w, hw⟩ := r.exists_branch i
  have : Nontrivial (MulAction.stabilizer Gal(M/F) w) :=
    Finite.one_lt_card_iff_nontrivial.mp ((r.branch hw).2.1.symm ▸ r.gt)
  obtain ⟨g, hg⟩ := exists_ne (1 : MulAction.stabilizer Gal(M/F) w)
  have hs := r.single_of_mem_stabilizer hw g
  refine ⟨g.val, hs, fun h ↦ hg (Subtype.ext (r.ext_aut ?_))⟩
  intro j
  by_cases hj : j = i
  · subst j; exact h
  exact hs j hj

end KummerFamily

end Nyll.NeukirchUchida.Gonality
