/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.DivisorCriterion
public import Nyll.NeukirchUchida.Horizontal.Slices

/-! # A generic family of divisors above the powers of two -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing ValuationSubring IntermediateField

variable {A : Type*} [Field A] [CharZero A] {d : ℕ}

theorem IndependentAt.conjugate {U : ValuationSubring A} {x : Fin d → A}
    (hi : IndependentAt U x) (g : Gal(A/ℚ)) :
    IndependentAt (U.comap g.toRingEquiv.toRingHom) (g.symm ∘ x) := by
  obtain ⟨hc, s, hs, ht⟩ := hi
  let V := U.comap g.toRingEquiv.toRingHom
  let f := U.comapHom g.toRingEquiv.toRingHom
  let e := ResidueField.map f
  have : CharZero (ResidueField V) := RingHom.charZero e
  have ha (i) : g.symm (x i) ∈ V := by
    change g (g.symm (x i)) ∈ U
    rw [g.apply_symm_apply, ← hs]
    exact (s i).property
  let a (i) : V := ⟨_, ha i⟩
  refine ⟨inferInstance, a, fun _ ↦ rfl, AlgebraicIndependent.of_comp e.toRatAlgHom ?_⟩
  have he (i) : f (a i) = s i := Subtype.ext ((g.apply_symm_apply _).trans (hs i).symm)
  change AlgebraicIndependent ℚ (fun i ↦ residue U (f (a i)))
  simp_rw [he]
  exact ht

theorem conjugate_proper {U : ValuationSubring A} (hu : U ≠ ⊤) (g : Gal(A/ℚ)) :
    U.comap g.toRingEquiv.toRingHom ≠ ⊤ := by
  intro h
  apply hu
  refine top_unique fun x _ ↦ ?_
  obtain ⟨y, rfl⟩ := g.surjective x
  exact show y ∈ U.comap g.toRingEquiv.toRingHom from h.symm ▸ mem_top y

/-- Choose a curve parameter at a finite level containing the given
function. The other coordinates remain independent in every fiber. -/
theorem divisor_slices (K : Type*) [Field K] [CharZero K] [Algebra K A]
    [Algebra.EssFiniteType ℚ K] [Algebra.IsAlgebraic K A]
    (hd : Algebra.trdeg ℚ K = ↑(d + 1)) {t : A} (ht : Transcendental ℚ t) :
    ∃ (U : ℕ → ValuationSubring A) (x : Fin d → A), GenericFamily atTop U ∧
      ∀ n, U n ≠ ⊤ ∧ IndependentAt (U n) x ∧ t - 2 ^ n ∈ (U n).nonunits := by
  let E := K⟮t⟯
  have : FiniteDimensional K E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral t)
  obtain ⟨_, hfg, hdeg⟩ := finiteExtension_trdeg K E
  have hE : Algebra.trdeg ℚ E = ↑(d + 1) := by
    simpa only [hd, Cardinal.lift_natCast, Cardinal.lift_eq_natCast_iff] using hdeg
  let y : E := ⟨t, mem_adjoin_simple_self K t⟩
  have hy : Transcendental ℚ y :=
    (transcendental_algebraMap_iff (algebraMap E A).injective).mp ht
  obtain ⟨k, hk, hdk, a, h₁, h₂, he⟩ := exists_curve_parameter hy
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ k
  have hk' : Algebra.trdeg ℚ k = d :=
    Cardinal.add_one_inj.mp (hdk.trans (hE.trans (Nat.cast_succ _)))
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.mp (hs.cardinalMk_eq_trdeg.trans hk')
  obtain ⟨v, _, hv, hu⟩ := exists_valuations_over_line k E
  let c (n : ℕ) := (2 : k) ^ n
  have hc : Function.Injective c := by
    have hi := (algebraMap ℚ k).injective.comp
      (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective
    simpa only [Function.comp_def, map_pow, map_ofNat] using hi
  choose U hU using fun n ↦ prolong (A := A) (v (c n)).valuationSubring
  let f := (algebraMap E A).comp (algebraMap k E)
  refine ⟨U, f ∘ (Subtype.val ∘ e.symm), ?_, fun n ↦ ?_⟩
  · apply genericFamily_of_comap (K := E)
    intro x
    by_cases hx : x = 0
    · subst x
      exact Eventually.of_forall fun n ↦ ((U n).comap (algebraMap E A)).zero_mem
    filter_upwards [(hc.tendsto_cofinite.mono_left atTop_le_cofinite).eventually (hu x hx)]
      with n hn
    rw [hU, Valuation.mem_valuationSubring_iff, hn]
  obtain ⟨hsurj, htriv, hval, _⟩ := hv (c n)
  refine ⟨fun h ↦ (discrete_coatom hsurj).1 ?_,
    independentAt_of_field f (fun z ↦ ?_) (hs.1.comp e.symm e.symm.injective), ?_⟩
  · rw [← hU, h]
    exact top_unique fun _ _ ↦ mem_top _
  · change algebraMap k E z ∈ (U n).comap (algebraMap E A)
    rw [hU, Valuation.mem_valuationSubring_iff]
    exact Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _
  · rw [he, show c n = 2 ^ n from rfl, map_pow, map_ofNat] at hval
    have hn : y - 2 ^ n ∈ ((U n).comap (algebraMap E A)).nonunits := by
      rw [hU, mem_nonunits_iff_or]
      by_cases h₀ : y - 2 ^ n = 0
      · exact Or.inl h₀
      exact Or.inr fun h ↦ hval.not_ge (((v (c n)).one_le_val_iff h₀).mpr
        ((v (c n)).mem_valuationSubring_iff _ |>.mp h))
    rw [nonunits_comap, map_sub, map_pow, map_ofNat] at hn
    exact hn

end Nyll.NeukirchUchida.Horizontal
