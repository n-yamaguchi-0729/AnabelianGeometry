/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.RegularLocal.QuotientRegular
public import StacksFrontier.RingTheory.RegularRing.GlobalDimension
public import Nyll.SchemeTheory.LocalGeometry.HeightOne.Localization
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
public import Mathlib.Order.Fin.Tuple

/-! # Regular local prime chains with characteristic-zero intermediate fields -/

public section

open IsLocalRing

namespace SchemeTheory

universe u

/-- A nonzero cotangent vector in a regular local ring generates a
height-one prime, because its quotient is again regular local. -/
theorem regularParameter_span_isPrime_height_one {R : Type u} [CommRing R]
    [IsRegularLocalRing R] {x : R} (hx : x ∈ maximalIdeal R)
    (hx₂ : x ∉ maximalIdeal R ^ 2) :
    (Ideal.span {x}).IsPrime ∧ (Ideal.span {x}).height = 1 := by
  let : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
    (quotient_isRegularLocalRing R x hx hx₂).1
  let : IsDomain R := IsRegularLocalRing.isDomain R
  have hdomain : IsDomain (R ⧸ Ideal.span {x}) :=
    IsRegularLocalRing.isDomain (R ⧸ Ideal.span {x})
  have hx₀ : x ≠ 0 := fun h => hx₂ (h ▸ (maximalIdeal R ^ 2).zero_mem)
  refine ⟨(Ideal.Quotient.isDomain_iff_prime _).mp hdomain, ?_⟩
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hx₀) (fun h => (IsLocalRing.notMem_maximalIdeal.mpr h) hx)

/-- The actual localization along a regular parameter is a discrete
valuation ring. -/
theorem isDiscreteValuationRing_at_regularParameter {R : Type u} [CommRing R]
    [IsRegularLocalRing R] {x : R} (hx : x ∈ maximalIdeal R)
    (hx₂ : x ∉ maximalIdeal R ^ 2) :
    let _ : (Ideal.span {x}).IsPrime := (regularParameter_span_isPrime_height_one hx hx₂).1
    let _ : IsDomain R := IsRegularLocalRing.isDomain R
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {x})) := by
  let J : Ideal R := Ideal.span {x}
  let _ : J.IsPrime := (regularParameter_span_isPrime_height_one hx hx₂).1
  let _ : IsDomain R := IsRegularLocalRing.isDomain R
  change IsDiscreteValuationRing (Localization.AtPrime J)
  have hreg : IsRegularLocalRing R := inferInstance
  have : IsRegularRing R := ((IsLocalRing.isRegularRing_tfae (R := R)).out 1 3).mp hreg
  exact EtaleFundamentalGroups.isDiscreteValuationRing_localizationAtPrime_of_height_eq_one
    R J (regularParameter_span_isPrime_height_one hx hx₂).2

/-- A regular local ring of dimension at least two has a regular parameter
whose quotient does not kill a given nonzero element. -/
theorem exists_regularParameter_avoiding_element {R : Type u} [CommRing R]
    [IsRegularLocalRing R] {a : R} (ha : a ≠ 0) (hd : 1 < ringKrullDim R) :
    ∃ x : R, x ∈ maximalIdeal R ∧ x ∉ maximalIdeal R ^ 2 ∧ a ∉ Ideal.span {x} := by
  let : IsDomain R := IsRegularLocalRing.isDomain R
  let M := maximalIdeal R
  let J := Ideal.span {a}
  let S := insert (M ^ 2) J.minimalPrimes
  have hS : S.Finite := J.finite_minimalPrimes_of_isNoetherianRing.insert _
  have hprime (I : Ideal R) (hI : I ∈ S) (h₂ : I ≠ M ^ 2) (_ : I ≠ M ^ 2) :
      I.IsPrime := ((Set.mem_insert_iff.mp hI).resolve_left h₂).isPrime
  have hM (I : Ideal R) (hI : I ∈ S) : ¬ M ≤ I := by
    rcases Set.mem_insert_iff.mp hI with h | h
    · subst I
      exact not_le_of_gt
        (maximalIdeal_sq_lt_of_ringKrullDim_ne_zero ((zero_lt_one.trans hd).ne.symm))
    · intro hMI
      have hHeight : I.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes J I h
      have hUpper : ((maximalIdeal R).height : WithBot ℕ∞) ≤ 1 := by
        exact_mod_cast (Ideal.height_mono hMI).trans hHeight
      rw [maximalIdeal_height_eq_ringKrullDim] at hUpper
      exact (not_le_of_gt hd) hUpper
  have hAvoid : ¬ (M : Set R) ⊆ ⋃ I ∈ S, (I : Set R) := by
    intro h
    obtain ⟨I, hI, hMI⟩ := (Ideal.subset_union_prime_finite hS (f := id)
      (M ^ 2) (M ^ 2) hprime).mp h
    exact hM I hI hMI
  obtain ⟨x, hx, hxS⟩ := Set.not_subset.mp hAvoid
  have hx₂ : x ∉ M ^ 2 := fun h =>
    hxS (Set.mem_iUnion₂.mpr ⟨M ^ 2, Set.mem_insert _ _, h⟩)
  refine ⟨x, hx, hx₂, ?_⟩
  intro hxa
  let : (Ideal.span {x}).IsPrime := (regularParameter_span_isPrime_height_one hx hx₂).1
  have ht := (regularParameter_span_isPrime_height_one hx hx₂).2
  have hMin : Ideal.span {x} ∈ J.minimalPrimes :=
    Ideal.mem_minimalPrimes_of_height_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxa))
      (ht.trans_le (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero ha)))
  exact hxS (Set.mem_iUnion₂.mpr
    ⟨Ideal.span {x}, Set.mem_insert_of_mem _ hMin, Ideal.mem_span_singleton_self x⟩)

private theorem charZero_of_nonzero_residueCharacteristic
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] (f : R →+* K)
    (h : (ringChar K : R) ≠ 0) : CharZero R := by
  have hK : ringChar K ≠ 0 := by
    intro hK
    apply h
    rw [hK, Nat.cast_zero]
  have hp := CharP.char_prime_of_ne_zero K hK
  apply (CharP.ringChar_zero_iff_CharZero R).mp
  by_contra hR
  have hq := CharP.char_prime_of_ne_zero R hR
  have hCast : (ringChar R : R) = 0 := CharP.cast_eq_zero R (ringChar R)
  have hCastK : (ringChar R : K) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg f hCast
  have hdiv := (CharP.cast_eq_zero_iff K (ringChar K) (ringChar R)).mp hCastK
  exact h ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdiv ▸ hCast)

/-- The dimension of a regular local ring of characteristic zero and dimension
at least two can be lowered by one while preserving characteristic zero. -/
theorem exists_characteristicZero_regularParameter {R : Type u} [CommRing R]
    [IsRegularLocalRing R] [CharZero R] (hd : 1 < ringKrullDim R) :
    ∃ x : R, ∃ hx : x ∈ maximalIdeal R, ∃ hx₂ : x ∉ maximalIdeal R ^ 2,
      let _ : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
        (quotient_isRegularLocalRing R x hx hx₂).1
      CharZero (R ⧸ Ideal.span {x}) := by
  let K := ResidueField R
  let p := ringChar K
  obtain ⟨x, hx, hx₂, ha⟩ := exists_regularParameter_avoiding_element
    (a := ((max 1 p : ℕ) : R))
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 p)))) hd
  refine ⟨x, hx, hx₂, ?_⟩
  let J : Ideal R := Ideal.span {x}
  let q := Ideal.Quotient.mk J
  let : IsRegularLocalRing (R ⧸ J) :=
    (quotient_isRegularLocalRing R x hx hx₂).1
  let : IsDomain (R ⧸ J) := IsRegularLocalRing.isDomain (R ⧸ J)
  let f : R ⧸ J →+* K := Ideal.Quotient.lift J (residue R) (by
    change J ≤ RingHom.ker (residue R)
    rw [ker_residue]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  by_cases hp : p = 0
  · let : CharZero K := (CharP.ringChar_zero_iff_CharZero K).mp hp
    exact ⟨fun m n h => Nat.cast_injective (R := K) (by
      simpa only [map_natCast] using congrArg f h)⟩
  · have hmax : max 1 p = p := max_eq_right (Nat.one_le_iff_ne_zero.mpr hp)
    have hpq : (p : R ⧸ J) ≠ 0 := by
      intro h
      apply ha
      rw [hmax]
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_natCast q p).trans h)
    exact charZero_of_nonzero_residueCharacteristic f hpq

/-- A maximal-length flag with regular local quotients and characteristic-zero
generic points until the closed point. -/
structure RegularPrimeChain (R : Type u) [CommRing R] [IsLocalRing R] (d : ℕ) where
  /-- The ideals of the flag, in order from the generic to the closed point. -/
  ideals : Fin (d + 1) → Ideal R
  /-- Consecutive ideals are strictly ordered. -/
  strictMono : StrictMono ideals
  /-- The flag starts at the zero ideal. -/
  first : ideals 0 = ⊥
  /-- The flag ends at the maximal ideal. -/
  last : ideals (Fin.last d) = maximalIdeal R
  /-- Each quotient is regular local. -/
  regular (i) : IsRegularLocalRing (R ⧸ ideals i)
  /-- The dimension drops by exactly one at each step. -/
  dimension (i) : ringKrullDim (R ⧸ ideals i) = (d - i.val : ℕ)
  /-- The quotients preceding the closed point have characteristic zero. -/
  charZero (i) (hi : i.val < d) : CharZero (R ⧸ ideals i)

private noncomputable def quotientComapEquiv
    {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (J : Ideal S) :
    R ⧸ J.comap f ≃+* S ⧸ J := by
  have h : J.comap f = RingHom.ker ((Ideal.Quotient.mk J).comp f) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
  exact (Ideal.quotEquivOfEq h).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hf))

private theorem exists_regularPrimeChain_of_dimension (d : ℕ) :
    ∀ {R : Type u} [CommRing R] [IsRegularLocalRing R] [CharZero R],
      (maximalIdeal R).spanFinrank = d → Nonempty (RegularPrimeChain R d) := by
  induction d using Nat.twoStepInduction with
  | zero =>
      intro R _ _ _ hd
      have hM : maximalIdeal R = ⊥ :=
        (Submodule.spanFinrank_eq_zero_iff_eq_bot
          (maximalIdeal R).fg_of_isNoetherianRing).mp hd
      let e := RingEquiv.quotientBot R
      let P : Fin 1 → Ideal R := fun _ => ⊥
      refine ⟨P, ?_, rfl, hM.symm, fun _ => IsRegularLocalRing.of_ringEquiv e.symm, ?_, ?_⟩
      · intro i j h
        have hij : i = j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
        subst j
        exact (lt_irrefl _ h).elim
      · intro i
        change ringKrullDim (R ⧸ (⊥ : Ideal R)) = (0 - i.val : ℕ)
        rw [Nat.zero_sub]
        rw [ringKrullDim_eq_of_ringEquiv e, ← IsRegularLocalRing.spanFinrank_maximalIdeal, hd]
      · intro i hi
        exact False.elim (Nat.not_lt_zero i.val hi)
  | one =>
      intro R _ _ _ hd
      let e := RingEquiv.quotientBot R
      let P : Fin 2 → Ideal R := Fin.cons ⊥ (fun _ => maximalIdeal R)
      have hM : (⊥ : Ideal R) < maximalIdeal R := by
        apply bot_lt_iff_ne_bot.mpr
        intro h
        exact one_ne_zero (hd.symm.trans
          ((Submodule.spanFinrank_eq_zero_iff_eq_bot
            (maximalIdeal R).fg_of_isNoetherianRing).mpr h))
      refine ⟨P, (Fin.strictMono_cons).mpr ⟨fun _ => hM, ?_⟩, rfl, rfl, ?_, ?_, ?_⟩
      · intro i j h
        exact False.elim (lt_irrefl _ ((Subsingleton.elim i j) ▸ h))
      · intro i
        refine Fin.cases (IsRegularLocalRing.of_ringEquiv e.symm) (fun j => ?_) i
        change IsRegularLocalRing (ResidueField R)
        infer_instance
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · change ringKrullDim (R ⧸ (⊥ : Ideal R)) = 1
          rw [ringKrullDim_eq_of_ringEquiv e, ← IsRegularLocalRing.spanFinrank_maximalIdeal, hd]
          rfl
        · change ringKrullDim (ResidueField R) = (1 - j.val.succ : ℕ)
          rw [ringKrullDim_eq_zero_of_isField (Field.toIsField (ResidueField R))]
          rw [Nat.sub_eq_zero_of_le (Nat.succ_le_succ (Nat.zero_le _))]
          rfl
      · intro i hi
        have h : i = 0 := Fin.ext (by change i.val = 0; omega)
        subst i
        exact charZero_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective
  | more d _ ih =>
      intro R _ _ _ hd
      have hDim : 1 < ringKrullDim R := by
        rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hd]
        exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos d)
      obtain ⟨x, hx, hx₂, hChar⟩ := exists_characteristicZero_regularParameter hDim
      let J := Ideal.span {x}
      let q : R →+* R ⧸ J := Ideal.Quotient.mk J
      let hq : Function.Surjective q := Ideal.Quotient.mk_surjective
      let : IsRegularLocalRing (R ⧸ J) :=
        (quotient_isRegularLocalRing R x hx hx₂).1
      let : CharZero (R ⧸ J) := hChar
      have hdQ : (maximalIdeal (R ⧸ J)).spanFinrank = d + 1 := by
        have h := RegularQuotientEngine.spanFinrank_maximalIdeal_quotient_succ_eq R hx hx₂
        exact Nat.succ.inj (h.trans hd)
      obtain ⟨Q⟩ := ih hdQ
      let P : Fin (d + 2 + 1) → Ideal R := Fin.cons ⊥ (fun i => (Q.ideals i).comap q)
      let e := RingEquiv.quotientBot R
      have hBot : (⊥ : Ideal R) < J := by
        apply bot_lt_iff_ne_bot.mpr
        intro h
        have hx₀ : x = 0 := Ideal.mem_bot.mp (h ▸ Ideal.mem_span_singleton_self x)
        exact hx₂ (hx₀ ▸ (maximalIdeal R ^ 2).zero_mem)
      have hFirst (i : Fin (d + 1 + 1)) : (⊥ : Ideal R) < (Q.ideals i).comap q := by
        apply hBot.trans_le
        have hqker : (⊥ : Ideal (R ⧸ J)).comap q = J := Ideal.mk_ker
        exact hqker.ge.trans (Ideal.comap_mono bot_le)
      have hP : StrictMono P :=
        Fin.strictMono_cons.mpr ⟨hFirst, (Ideal.orderEmbeddingOfSurjective q hq).strictMono.comp
          Q.strictMono⟩
      have hLast : P (Fin.last (d + 2)) = maximalIdeal R := by
        rw [← Fin.succ_last, show P (Fin.last (d + 1)).succ =
          (Q.ideals (Fin.last (d + 1))).comap q from rfl, Q.last]
        let : IsLocalHom q := IsLocalHom.of_surjective q hq
        exact maximalIdeal_comap q
      refine ⟨P, hP, rfl, hLast, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases (IsRegularLocalRing.of_ringEquiv e.symm) (fun j => ?_) i
        let : IsRegularLocalRing ((R ⧸ J) ⧸ Q.ideals j) := Q.regular j
        exact IsRegularLocalRing.of_ringEquiv (quotientComapEquiv q hq (Q.ideals j)).symm
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · change ringKrullDim (R ⧸ (⊥ : Ideal R)) = (d + 2 : ℕ)
          rw [ringKrullDim_eq_of_ringEquiv e, ← IsRegularLocalRing.spanFinrank_maximalIdeal, hd]
        · change ringKrullDim (R ⧸ (Q.ideals j).comap q) = (d + 2 - j.val.succ : ℕ)
          have hsub : d + 2 - j.val.succ = d + 1 - j.val := by omega
          rw [ringKrullDim_eq_of_ringEquiv (quotientComapEquiv q hq (Q.ideals j)),
            Q.dimension, hsub]
      · intro i
        refine Fin.cases
          (fun _ => charZero_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective)
          (fun j hj => ?_) i
        let : CharZero ((R ⧸ J) ⧸ Q.ideals j) := Q.charZero j (Nat.lt_of_succ_lt_succ hj)
        let eQ := (quotientComapEquiv q hq (Q.ideals j)).symm
        exact charZero_of_injective_ringHom (f := eQ.toRingHom) eQ.injective

/-- A regular local ring of characteristic zero admits a full regular prime
chain through its closed point, with characteristic zero at every
intermediate generic point. -/
theorem exists_regularPrimeChain {R : Type u} [CommRing R] [IsRegularLocalRing R] [CharZero R] :
    Nonempty (RegularPrimeChain R (maximalIdeal R).spanFinrank) :=
  exists_regularPrimeChain_of_dimension _ rfl

/-- Each member of the regular chain is a prime ideal. -/
theorem RegularPrimeChain.isPrime {R : Type u} [CommRing R] [IsLocalRing R] {d : ℕ}
    (C : RegularPrimeChain R d) (i : Fin (d + 1)) : (C.ideals i).IsPrime := by
  let : IsRegularLocalRing (R ⧸ C.ideals i) := C.regular i
  exact (Ideal.Quotient.isDomain_iff_prime _).mp (IsRegularLocalRing.isDomain _)

/-- The fraction fields at all intermediate points have characteristic zero. -/
theorem RegularPrimeChain.charZeroFractionField
    {R : Type u} [CommRing R] [IsLocalRing R] {d : ℕ}
    (C : RegularPrimeChain R d) (i : Fin (d + 1)) (hi : i.val < d) :
    let _ : IsDomain (R ⧸ C.ideals i) := (Ideal.Quotient.isDomain_iff_prime _).mpr (C.isPrime i)
    CharZero (FractionRing (R ⧸ C.ideals i)) := by
  let : CharZero (R ⧸ C.ideals i) := C.charZero i hi
  exact charZero_of_injective_algebraMap
    (IsFractionRing.injective (R ⧸ C.ideals i) (FractionRing (R ⧸ C.ideals i)))

end SchemeTheory
