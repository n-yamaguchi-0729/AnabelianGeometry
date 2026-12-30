/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Nyll.SchemeTheory.FunctionFields.AlgebraAlgHomApplyNeZero

/-! # Projecting constructible sets along characters over an algebraically closed field -/

@[expose] public section

namespace AlgebraicCurve.Constructible

open PrimeSpectrum Topology

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- The prime corresponding to a field-valued character. -/
def characterPrime (x : A →ₐ[K] K) : PrimeSpectrum A :=
  ⟨RingHom.ker x.toRingHom, RingHom.ker_isPrime x.toRingHom⟩

theorem mem_characterPrime (x : A →ₐ[K] K) (a : A) :
    a ∈ (characterPrime x).asIdeal ↔ x a = 0 := Iff.rfl

theorem characterPrime_comp (f : A →ₐ[K] B) (y : B →ₐ[K] K) :
    characterPrime (y.comp f) = comap f.toRingHom (characterPrime y) := by
  apply PrimeSpectrum.ext
  exact Ideal.ext fun _ => Iff.rfl

private theorem quotient_character (f : A →ₐ[K] B) (x : A →ₐ[K] K) (p : PrimeSpectrum B)
    (hp : comap f.toRingHom p = characterPrime x) (a : A) :
    Ideal.Quotient.mk p.asIdeal (f a) = algebraMap K (B ⧸ p.asIdeal) (x a) := by
  have h : a - algebraMap K A (x a) ∈ (comap f.toRingHom p).asIdeal := by
    rw [hp, mem_characterPrime, map_sub, x.commutes, Algebra.algebraMap_self_apply, sub_self]
  change f (a - algebraMap K A (x a)) ∈ p.asIdeal at h
  rw [map_sub, f.commutes] at h
  exact (Ideal.Quotient.eq.mpr h)

private theorem finiteType_quotient (f : A →ₐ[K] B) (hf : f.FiniteType)
    (x : A →ₐ[K] K) (p : PrimeSpectrum B)
    (hp : comap f.toRingHom p = characterPrime x) : Algebra.FiniteType K (B ⧸ p.asIdeal) := by
  have he : (Ideal.Quotient.mk p.asIdeal).comp f.toRingHom =
      (algebraMap K (B ⧸ p.asIdeal)).comp x.toRingHom :=
    RingHom.ext (quotient_character f x p hp)
  have hh := RingHom.FiniteType.comp_surjective (f := f.toRingHom) hf
    (g := Ideal.Quotient.mk p.asIdeal) Ideal.Quotient.mk_surjective
  rw [he] at hh
  exact RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.of_comp_finiteType hh)

variable [IsAlgClosed K]

/-- A constructible point above a character can be specialized to
another character in the same constructible set. Finite type is
only required of the relative algebra. -/
theorem exists_character_above (f : A →ₐ[K] B) (hf : f.FiniteType)
    (x : A →ₐ[K] K) {S : Set (PrimeSpectrum B)} (hs : IsConstructible S)
    (hx : characterPrime x ∈ comap f.toRingHom '' S) :
    ∃ y : B →ₐ[K] K, y.comp f = x ∧ characterPrime y ∈ S := by
  obtain ⟨D, rfl⟩ := exists_constructibleSetData_iff.mpr hs
  obtain ⟨p, hm, hp⟩ := hx
  simp only [ConstructibleSetData.toSet, Set.mem_iUnion] at hm
  obtain ⟨d, hd, h₁, h₂⟩ := hm
  have hn : Ideal.Quotient.mk p.asIdeal d.f ≠ 0 := by
    intro h
    exact h₂ ((mem_zeroLocus _ _).mpr
      (Set.singleton_subset_iff.mpr (Ideal.Quotient.eq_zero_iff_mem.mp h)))
  have : Algebra.FiniteType K (B ⧸ p.asIdeal) := finiteType_quotient f hf x p hp
  obtain ⟨χ, hχ⟩ := Algebra.exists_algHom_forall_apply_ne_zero_of_finiteType_of_isAlgClosed
    (k := K) (fun _ : Unit => Ideal.Quotient.mk p.asIdeal d.f) (fun _ => hn)
  let y := χ.comp (Ideal.Quotient.mkₐ K p.asIdeal)
  refine ⟨y, ?_, ?_⟩
  · apply AlgHom.ext
    intro a
    change χ (Ideal.Quotient.mk p.asIdeal (f a)) = x a
    rw [quotient_character f x p hp, χ.commutes, Algebra.algebraMap_self_apply]
  · simp only [ConstructibleSetData.toSet, Set.mem_iUnion]
    refine ⟨d, hd, (mem_zeroLocus _ _).mpr ?_, ?_⟩
    · intro b hb
      change χ (Ideal.Quotient.mk p.asIdeal b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_zeroLocus _ _).mp h₁ hb), map_zero]
    · intro h
      exact hχ () ((mem_zeroLocus _ _).mp h (Set.mem_singleton _))

/-- Chevalley's image on the spectrum recovers the exact existential
condition on characters, with no exceptional field points. -/
theorem characterPrime_mem_image_iff (f : A →ₐ[K] B) (hf : f.FiniteType)
    (x : A →ₐ[K] K) {S : Set (PrimeSpectrum B)} (hs : IsConstructible S) :
    characterPrime x ∈ comap f.toRingHom '' S ↔
      ∃ y : B →ₐ[K] K, y.comp f = x ∧ characterPrime y ∈ S := by
  refine ⟨exists_character_above f hf x hs, ?_⟩
  rintro ⟨y, rfl, hy⟩
  exact ⟨characterPrime y, hy, (characterPrime_comp f y).symm⟩

end AlgebraicCurve.Constructible
