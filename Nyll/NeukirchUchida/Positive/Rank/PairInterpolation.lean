/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorInterpolation
public import Nyll.NeukirchUchida.Positive.Rank.HorizontalDivisor

/-! # Reconstructing functions by simultaneous tests at pairs of divisors -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField IsLocalRing

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    [Algebra k A] [IsScalarTower k K A]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "Divs" k:max F:max E:max =>
  {U : ValuationSubring E // IsDivisorial k (U.comap (algebraMap F E))}

local notation "w" u:max => (Subtype.val (divisorialEquiv k l φ u) : ValuationSubring B)

/-- The proposed value specializes correctly wherever it is regular. -/
@[expose] def AgreesAt
    (r : ∀ u : Divs k K A, ResidueField (w u) ≃+* ResidueField u.val)
    (b : B) (x : A) (u : Divs k K A) : Prop :=
  ∀ hx : x ∈ u.val, ∃ hb : b ∈ w u,
    r u (residue (w u) ⟨b, hb⟩) = residue u.val ⟨x, hx⟩

/-- For any choice of a one-variable subfield, one divisor already
determines a putative lift algebraic over that field. -/
theorem exists_separating_divisor
    (r : ∀ u : Divs k K A, ResidueField (w u) ≃+* ResidueField u.val) (b : B)
    (hd : 1 < Algebra.trdeg k K) (t : A) :
    ∃ u : Divs k K A, ∀ x y : A, IsAlgebraic k⟮t⟯ x → IsAlgebraic k⟮t⟯ y →
      AgreesAt k l φ r b x u → AgreesAt k l φ r b y u → x = y := by
  obtain ⟨U, hu, hU⟩ := horizontal_divisor k hd t
  refine ⟨⟨U, hu⟩, fun x y hx hy hx' hy' ↦ ?_⟩
  have ax := hU x hx
  have ay := hU y hy
  obtain ⟨_, ex⟩ := hx' ax
  obtain ⟨_, ey⟩ := hy' ay
  have he : residue U (⟨x, ax⟩ - ⟨y, ay⟩) = 0 := by
    rw [map_sub, ex.symm.trans ey, sub_self]
  have hn : x - y ∈ U.nonunits :=
    U.coe_mem_nonunits_iff.mpr ((residue_eq_zero_iff _).mp he)
  have hsub : IsAlgebraic k⟮t⟯ (x - y) := (hx.isIntegral.sub hy.isIntegral).isAlgebraic
  exact sub_eq_zero.mp ((U.mem_nonunits_iff_or.mp hn).resolve_right
    (not_not.mpr (hU _ hsub.inv)))

/-- In dimension at least two, the lift of each function may be
chosen separately for each pair of divisors. The one uniform
requirement is algebraic dependence on a fixed parameter for that
function. Neither the degree nor the field of definition of the
representatives is bounded. -/
theorem realization_iff_pair_interpolation (hd : 1 < Algebra.trdeg k K) :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∃ R : ∀ u : Divs k K A, ResidueField (w u) ≃+* ResidueField u.val,
        ∀ c : B, ∃ t : A, ∀ u v : Divs k K A, ∃ x : A, IsAlgebraic k⟮t⟯ x ∧
          AgreesAt k l φ R c x u ∧ AgreesAt k l φ R c x v := by
  rw [realization_iff_residue_interpolation k l φ]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R, fun c ↦ ?_⟩
    obtain ⟨a, ha⟩ := hR c
    have h : IsAlgebraic k⟮a⟯ a :=
      isAlgebraic_algebraMap (A := A) (AdjoinSimple.gen k a)
    exact ⟨a, fun u v ↦ ⟨a, h, ha u, ha v⟩⟩
  rintro ⟨R, hR⟩
  refine ⟨R, fun c ↦ ?_⟩
  obtain ⟨t, ht⟩ := hR c
  obtain ⟨u, hu⟩ := exists_separating_divisor k l φ R c hd t
  obtain ⟨a, ha, ha', _⟩ := ht u u
  refine ⟨a, fun v ↦ ?_⟩
  obtain ⟨x, hx, hx', hxv⟩ := ht u v
  rw [hu a x ha hx ha' hx']
  exact hxv

end Nyll.NeukirchUchida.Positive
