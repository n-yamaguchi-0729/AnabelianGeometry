/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.DegreeOnePrimes
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Independent Galois orbits of square classes

Use arbitrarily many unramified primes of residue degree one over distinct rational primes.
Their conjugates are distinct. The Chinese remainder theorem supplies one
radicand for each orbit, with a simple zero at the chosen prime and residue
one modulo the squares of the remaining primes.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open NumberField IsDedekindDomain
open scoped Pointwise

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

private theorem free_prime (bad : Finset ℕ) :
    ∃ P : HeightOneSpectrum (𝓞 K), Ideal.absNorm (P.asIdeal.under ℤ) ∉ bad ∧
      MulAction.stabilizer Gal(K/ℚ) P.asIdeal = ⊥ := by
  obtain ⟨q, hq, hbad, P, hp, hf, hu⟩ :=
    AlgebraicNumberTheory.PrimeSelection.exists_unramified_degreeOnePrime_not_mem K bad
  let p := Ideal.span ({(q : ℤ)} : Set ℤ)
  have : Fact q.Prime := ⟨hq⟩
  have : p.IsMaximal := Int.ideal_span_isMaximal_of_prime q
  have : P.asIdeal.LiesOver p := hp
  have : Algebra.IsUnramifiedAt ℤ P.asIdeal := hu
  refine ⟨P, ?_, Subgroup.eq_bot_of_card_eq _ ?_⟩
  · rwa [← Ideal.over_def P.asIdeal p, show Ideal.absNorm p = q by
      simp only [Ideal.absNorm_span_singleton, Algebra.norm_self, MonoidHom.id_apply,
        Int.natAbs_natCast, p]]
  · rw [Ideal.card_stabilizer_eq p P.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx p P.asIdeal Gal(K/ℚ),
      Ideal.inertiaDegIn_eq_inertiaDeg p P.asIdeal Gal(K/ℚ),
      Ideal.ramificationIdx_eq_one, hf, one_mul]

private theorem free_orbits (ι : Type*) [Finite ι] :
    ∃ P : ι → HeightOneSpectrum (𝓞 K),
      Function.Injective fun i : ι × Gal(K/ℚ) ↦ i.2 • (P i.1).asIdeal := by
  classical
  let s := {n : ℕ | ∃ P : HeightOneSpectrum (𝓞 K), Ideal.absNorm (P.asIdeal.under ℤ) = n ∧
    MulAction.stabilizer Gal(K/ℚ) P.asIdeal = ⊥}
  have h : s.Infinite := by
    intro hs
    obtain ⟨P, hp, hP⟩ := free_prime K hs.toFinset
    exact hp (hs.mem_toFinset.mpr ⟨P, rfl, hP⟩)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let a : ι → s := fun i ↦ h.natEmbedding s (e i)
  choose f hf hs using fun i ↦ (a i).property
  have hn : Function.Injective fun i ↦ Ideal.absNorm ((f i).asIdeal.under ℤ) := by
    intro i j hij
    apply e.injective
    exact Fin.ext ((h.natEmbedding s).injective (Subtype.ext
      ((hf i).symm.trans (hij.trans (hf j)))))
  refine ⟨f, ?_⟩
  rintro ⟨b, g⟩ ⟨c, h⟩ (he : g • (f b).asIdeal = h • (f c).asIdeal)
  have hsub := congrArg (Ideal.under ℤ) he
  rw [Ideal.under_smul, Ideal.under_smul] at hsub
  obtain rfl : b = c := hn (congrArg Ideal.absNorm hsub)
  have hfix : h⁻¹ * g ∈ MulAction.stabilizer Gal(K/ℚ) (f b).asIdeal :=
    MulAction.mem_stabilizer_iff.mpr (by rw [mul_smul, he, inv_smul_smul])
  rw [hs, Subgroup.mem_bot, inv_mul_eq_one] at hfix
  rw [hfix]

section ChineseRemainder

variable {R ι : Type*} [CommRing R] [IsDedekindDomain R] {I : ι → Ideal R}

private theorem marker [Finite ι] (hI : ∀ i, (I i).IsPrime) (h₀ : ∀ i, I i ≠ ⊥)
    (hinj : Function.Injective I) (i : ι) :
    ∃ x : R, x ∈ I i ∧ x ∉ I i ^ 2 ∧ ∀ j, j ≠ i → x - 1 ∈ I j ^ 2 := by
  classical
  have cop : Pairwise (Function.onFun IsCoprime (fun j ↦ I j ^ 2)) := by
    intro j k hjk
    exact IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.mpr
      (((hI j).isMaximal (h₀ j)).coprime_of_ne ((hI k).isMaximal (h₀ k)) (hinj.ne hjk)))
  obtain ⟨u, hu, hu'⟩ := exists_mem_notMem_of_lt
    ((I i).pow_lt_self (h₀ i) (hI i).ne_top 2 le_rfl)
  obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal cop (fun j ↦ if j = i then u else 1)
  have h : x - u ∈ I i ^ 2 := by simpa using hx i
  refine ⟨x, ?_, ?_, fun j hj ↦ by simpa [hj] using hx j⟩
  · exact (I i).sub_mem_iff_left hu |>.mp (Ideal.pow_le_self (by decide : 2 ≠ 0) h)
  · exact fun he ↦ hu' ((I i ^ 2).sub_mem_iff_right he |>.mp h)

private theorem nonsquare_product {E : Type*} [Field E] [Algebra R E] [IsFractionRing R E]
    (u : ι → R) (hI : ∀ i, (I i).IsPrime) (hu : ∀ i, u i ∈ I i ∧ u i ∉ I i ^ 2)
    (h : ∀ i j, i ≠ j → u j - 1 ∈ I i ^ 2) (s : Finset ι) (hs : s.Nonempty) :
    ¬ IsSquare (algebraMap R E (∏ i ∈ s, u i)) := by
  obtain ⟨i, hi⟩ := hs
  have hcongr : (∏ j ∈ s, u j) - u i ∈ I i ^ 2 := by
    apply Ideal.Quotient.eq.mp
    rw [map_prod]
    refine Finset.prod_eq_single_of_mem i hi fun j _ hji ↦ ?_
    exact (Ideal.Quotient.eq.mpr (h i j hji.symm)).trans (map_one _)
  intro hsquare
  obtain ⟨x, hx⟩ := hsquare.exists_sq
  have hx' : IsIntegral R x := IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [← hx]; exact isIntegral_algebraMap)
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hx'
  rw [← map_pow] at hx
  rw [IsFractionRing.injective R E hx] at hcongr
  have hy : y ∈ I i := (hI i).mem_of_pow_mem 2
    (((I i).sub_mem_iff_left (hu i).1).mp (Ideal.pow_le_self (by decide : 2 ≠ 0) hcongr))
  exact (hu i).2 (((I i ^ 2).sub_mem_iff_right (Ideal.pow_mem_pow hy 2)).mp hcongr)

end ChineseRemainder

/-- Arbitrarily many independent regular Galois orbits in the square-class
group of a Galois number field. -/
theorem independent_square_orbits_finite (ι : Type*) [Finite ι]
    {G : Type*} [Group G] (e : G ≃* Gal(K/ℚ)) :
    ∃ u : ι → K, ∀ s : Finset (ι × G), s.Nonempty →
      ¬ IsSquare (∏ i ∈ s, e i.2 (u i.1)) := by
  have : Finite G := Finite.of_injective e e.injective
  obtain ⟨P, hp⟩ := free_orbits K ι
  let I (i : ι × G) := e i.2 • (P i.1).asIdeal
  have hI (i : ι × G) : (I i).IsPrime := by unfold I; infer_instance
  have h₀ (i : ι × G) : I i ≠ ⊥ := by
    intro he
    have hbot := congrArg ((e i.2)⁻¹ • ·) he
    exact (P i.1).ne_bot (by simpa [I] using hbot)
  have hinj : Function.Injective I := by
    intro i j hij
    have he := hp (a₁ := (i.1, e i.2)) (a₂ := (j.1, e j.2)) hij
    exact Prod.ext (Prod.mk.inj he).1 (e.injective (Prod.mk.inj he).2)
  choose x hx hx' hsub using fun b ↦ marker hI h₀ hinj (b, 1)
  let u (i : ι × G) : 𝓞 K := e i.2 • x i.1
  have hpow (g : Gal(K/ℚ)) (J : Ideal (𝓞 K)) : (g • J) ^ 2 = g • (J ^ 2) := by
    rw [Ideal.pointwise_smul_def, Ideal.pointwise_smul_def, Ideal.map_pow]
  have hu (i : ι × G) : u i ∈ I i ∧ u i ∉ I i ^ 2 := by
    unfold u I
    rw [hpow, Ideal.smul_mem_pointwise_smul_iff, Ideal.smul_mem_pointwise_smul_iff]
    simpa [I] using And.intro (hx i.1) (hx' i.1)
  have h (i j : ι × G) (hij : i ≠ j) : u j - 1 ∈ I i ^ 2 := by
    have hn : (i.1, j.2⁻¹ * i.2) ≠ (j.1, 1) := by
      intro he
      exact hij (Prod.ext (Prod.mk.inj he).1 (inv_mul_eq_one.mp (Prod.mk.inj he).2).symm)
    have he : I i = e j.2 • I (i.1, j.2⁻¹ * i.2) := by
      simp only [map_mul, map_inv, mul_smul, smul_inv_smul, I]
    have hsmul : u j - 1 = e j.2 • (x j.1 - 1) := by
      let σ := MulSemiringAction.toRingEquiv Gal(K/ℚ) (𝓞 K) (e j.2)
      change σ (x j.1) - 1 = σ (x j.1 - 1)
      rw [map_sub, map_one]
    rw [he, hpow, hsmul, Ideal.smul_mem_pointwise_smul_iff]
    exact hsub j.1 _ hn
  refine ⟨fun b ↦ x b, fun s hs ↦ ?_⟩
  have := nonsquare_product (E := K) u hI hu h s hs
  rw [map_prod] at this
  exact this

/-- Two independent regular Galois orbits in the square-class group of a
Galois number field. The indexing group can be any presentation of the
Galois group, such as a quotient of the absolute Galois group. -/
theorem independent_square_orbits {G : Type*} [Group G] (e : G ≃* Gal(K/ℚ)) :
    ∃ u : Bool → K, ∀ s : Finset (Bool × G), s.Nonempty →
      ¬ IsSquare (∏ i ∈ s, e i.2 (u i.1)) :=
  independent_square_orbits_finite K Bool e

end Nyll.NeukirchUchida.ArithmeticPlaces
