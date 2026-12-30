/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Nyll.GaloisCohomology.FieldTheory.FiniteAlgebraicConstants
public import Nyll.NeukirchUchida.KummerValuation
public import Nyll.NeukirchUchida.NormDivisibility
public import Nyll.NeukirchUchida.Dimension
public import Nyll.NeukirchUchida.NormSpecialization
public import Nyll.NeukirchUchida.Order
public import Nyll.NeukirchUchida.Transcendental

/-!
# Kummer rigidity for two embeddings

The exponent may depend on the element and on the modulus. Only the target
is required to be finitely generated over the rationals.
-/

public section

namespace Nyll.NeukirchUchida

open Module IntermediateField NumberField IsDedekindDomain HeightOneSpectrum

variable {D F : Type*} [Field D] [Field F] [CharZero D]
    (f g : D →+* F)
    (h : ∀ x : D, x ≠ 0 → ∀ n : ℕ, n ≠ 0 →
      ∃ a : ℕ, a.Coprime n ∧ ∃ w : F, g x = w ^ n * f x ^ a)

include h in
private theorem eq_of_kummer_numberField [NumberField F] : f = g := by
  have : NumberField D := { to_finiteDimensional :=
    FiniteDimensional.of_injective f.toRatAlgHom.toLinearMap f.injective }
  let i := algebraMap (𝓞 D) D
  let j := algebraMap (𝓞 F) F
  let p := RingOfIntegers.mapRingHom f
  let q := RingOfIntegers.mapRingHom g
  have hd (u : 𝓞 D) : p u ∣ q u := by
    by_cases hu : u = 0
    · simp only [hu, map_zero, dvd_refl]
    have hx : i u ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective _ _)).mpr hu
    have hp : j (p u) ≠ 0 := (map_ne_zero f).mpr hx
    have hq : j (q u) ≠ 0 := (map_ne_zero g).mpr hx
    obtain ⟨z, hz⟩ := mem_integers_of_valuation_le_one F (j (q u) / j (p u)) fun v ↦ by
      have he : v.valuation F (j (p u)) = v.valuation F (j (q u)) :=
        valuation_eq_of_kummer _ hp hq (h _ hx) (v.valuation_le_one _) (v.valuation_le_one _)
      rw [map_div₀, ← he, div_self ((Valuation.ne_zero_iff _).mpr hp)]
    refine ⟨z, IsFractionRing.injective (𝓞 F) F ?_⟩
    rw [map_mul, mul_comm]
    exact ((eq_div_iff hp).mp hz).symm
  have he (u : 𝓞 D) : f (i u) = g (i u) := by
    suffices p u = q u from congrArg j this
    exact eq_of_sub_int_dvd fun n ↦ by simpa only [map_sub, map_intCast] using hd (u - n)
  ext x
  obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (𝓞 D) x
  rw [map_div₀, map_div₀, he, he]

variable [CharZero F] [Algebra.EssFiniteType ℚ F]

include h in
private theorem eq_of_kummer_transcendental {x : D} (hx : Transcendental ℚ (f x)) :
    f x = g x := by
  symm
  by_contra hne
  obtain ⟨k, alg, fin, hX⟩ := exists_ratFunc_algebra hx
  have hev := eventually_norm_sub_eval_ne_zero (k := k) (y := g x) (by rwa [hX])
  obtain ⟨c, hc⟩ := ((Nat.cast_injective (R := k)).tendsto_cofinite.eventually hev).exists
  let d := finrank (RatFunc k) F
  have hxc : x - (c : D) ≠ 0 :=
    sub_ne_zero.mpr fun he ↦ hx (by rw [he, map_natCast]; exact isAlgebraic_natCast c)
  obtain ⟨a, ha, z, hz⟩ := h _ hxc (d + 1) (Nat.succ_ne_zero _)
  have he : g x - algebraMap (RatFunc k) F (RatFunc.C (c : k)) =
      z ^ (d + 1) * algebraMap (RatFunc k) F (RatFunc.X - RatFunc.C (c : k)) ^ a := by
    simpa only [map_sub, map_natCast, hX] using hz
  have hd : d + 1 ∣ d * a := by
    apply dvd_of_eval_ne_zero (z := Algebra.norm (RatFunc k) z) hc
    rw [he, map_mul, map_pow, map_pow, Algebra.norm_algebraMap, pow_mul]
  exact (Nat.not_succ_le_self d) (Nat.le_of_dvd Module.finrank_pos
    (ha.symm.dvd_of_dvd_mul_right hd))

include h in
/-- Two embeddings coincide if the induced Kummer classes of each element
agree up to a unit exponent for every positive modulus. -/
theorem eq_of_kummer : f = g := by
  by_cases ht : ∃ t : D, Transcendental ℚ (f t)
  · obtain ⟨t, ht⟩ := ht
    ext x
    by_cases hx : IsAlgebraic ℚ (f x)
    · have hsum : Transcendental ℚ (f (t + x)) := by
        rw [map_add]
        exact fun h ↦ ht (by simpa only [add_sub_cancel_right] using h.sub hx)
      have he := eq_of_kummer_transcendental f g h hsum
      rw [map_add, map_add, eq_of_kummer_transcendental f g h ht] at he
      exact add_left_cancel he
    exact eq_of_kummer_transcendental f g h hx
  have halg (u : D →+* F) (x : D) : IsAlgebraic ℚ (u x) := by
    rw [← RingHom.toRatAlgHom_apply, isAlgebraic_algHom_iff _ u.injective,
      ← isAlgebraic_algHom_iff f.toRatAlgHom f.injective]
    exact not_not.mp fun h ↦ ht ⟨x, h⟩
  let C := algebraicClosure ℚ F
  have : NumberField C :=
    { to_finiteDimensional := FieldTheory.finite_algebraic_subextension ℚ C F }
  let lift (u : D →+* F) := u.codRestrict C (fun x ↦ mem_algebraicClosure_iff.mpr (halg u x))
  suffices lift f = lift g by
    ext x
    exact congrArg Subtype.val (DFunLike.congr_fun this x)
  apply eq_of_kummer_numberField
  intro x hx n hn
  obtain ⟨a, ha, w, hw⟩ := h _ hx _ hn
  have hw' : IsAlgebraic ℚ w := by
    apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn)
    rw [(eq_div_iff (pow_ne_zero a ((map_ne_zero f).mpr hx))).mpr hw.symm]
    exact mem_algebraicClosure_iff.mp
      (C.div_mem (lift g x).property ((lift f x) ^ a).property)
  refine ⟨a, ha, ⟨w, mem_algebraicClosure_iff.mpr hw'⟩, Subtype.ext ?_⟩
  exact hw

end Nyll.NeukirchUchida
