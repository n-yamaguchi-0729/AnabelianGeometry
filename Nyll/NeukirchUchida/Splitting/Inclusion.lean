/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Nyll.NeukirchUchida.Splitting.Free

/-!
# Detecting inclusions by completely split primes

For an inclusion of finite Galois extensions, take a prime of degree one
downstairs that does not admit two such lifts. Complete splitting upstairs
then forces every automorphism fixing the smaller field to fix the larger.
-/

@[expose] public section

open NumberField IsDedekindDomain Filter Ideal IntermediateField MulAction
open scoped Pointwise

namespace Nyll.NeukirchUchida.Splitting

variable {A : Type*} [Field A] [CharZero A] [IsGalois ℚ A]

/-- Every decomposition group over the rational prime `n` lies in `M`. -/
def SplitsAt (M : Subgroup Gal(A/ℚ)) (n : ℕ) : Prop :=
  ∀ P : Ideal (𝓞 A), P.IsPrime → absNorm (P.under ℤ) = n → stabilizer Gal(A/ℚ) P ≤ M

local instance : SMulCommClass Gal(A/ℚ) ℤ (𝓞 A) where
  smul_comm g n a := map_zsmul (MulSemiringAction.toRingHom _ (𝓞 A) g) n a

variable {E F : IntermediateField ℚ A} [NumberField E] [NumberField F]
    [IsGalois ℚ E] [IsGalois ℚ F]

theorem splitsAt_of_prime_norm (p : HeightOneSpectrum (𝓞 E))
    (hp : (absNorm p.asIdeal).Prime) (hu : Algebra.IsUnramifiedAt ℤ p.asIdeal) :
    SplitsAt E.fixingSubgroup (absNorm p.asIdeal) := by
  intro P hP hn
  apply (stabilizer_le_iff E P).mpr
  apply free_of_prime_norm p hp hu
  rw [Ideal.under_under, ← Int.ideal_span_absNorm_eq_self (P.under ℤ), hn]
  exact span_singleton_absNorm hp

private theorem two_lifts [Algebra E F] [IsScalarTower (𝓞 E) (𝓞 F) (𝓞 A)]
    (p : HeightOneSpectrum (𝓞 E)) (hp : (absNorm p.asIdeal).Prime)
    (hE : SplitsAt E.fixingSubgroup (absNorm p.asIdeal))
    (hF : SplitsAt F.fixingSubgroup (absNorm p.asIdeal))
    {g : Gal(A/ℚ)} (hg : g ∈ E.fixingSubgroup) (hne : g ∉ F.fixingSubgroup) :
    TwoAbove F p := by
  obtain ⟨P, hP, hover⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 A) p.asIdeal
  have he : P.under (𝓞 E) = p.asIdeal := (P.over_def _).symm
  have hnorm : absNorm (P.under ℤ) = absNorm p.asIdeal := by
    rw [← Ideal.under_under (B := 𝓞 E), he, under_def, ← span_singleton_absNorm hp]
    simp only [absNorm_span_singleton, Algebra.norm_self, MonoidHom.id_apply, Int.natAbs_natCast]
  have ht := (under_smul_eq_iff E P (hE P hP.isPrime hnorm) g).mpr hg
  have hd := mt (under_smul_eq_iff F P (hF P hP.isPrime hnorm) g).mp hne
  have lift (Q : Ideal (𝓞 A)) [Q.IsPrime] (hq : Q.under (𝓞 E) = p.asIdeal)
      (hn : absNorm (Q.under ℤ) = absNorm p.asIdeal) :
      ∃ q : HeightOneSpectrum (𝓞 F), q.asIdeal = Q.under (𝓞 F) ∧
        q.under (𝓞 E) = p ∧ absNorm q.asIdeal = absNorm p.asIdeal := by
    have hz : Q.under (𝓞 F) ≠ ⊥ := by
      intro hz
      rw [← Ideal.under_under (B := 𝓞 F), hz, Ideal.under_bot] at hq
      exact p.ne_bot hq.symm
    have hf := (stabilizer_le_iff F Q).mp (hF Q ‹_› hn)
    refine ⟨⟨_, inferInstance, hz⟩, rfl, HeightOneSpectrum.ext ?_, ?_⟩
    · exact (Ideal.under_under Q).trans hq
    · exact (absNorm_of_free _ hz hf).trans ((congrArg absNorm (Ideal.under_under Q)).trans hn)
  obtain ⟨x, hx, hx'⟩ := lift P he hnorm
  obtain ⟨y, hy, hy'⟩ := lift (g • P) (ht.trans he) (by rwa [Ideal.under_smul])
  have hn : y ≠ x := fun h ↦ hd (hy.symm.trans (h ▸ hx))
  let e := fun b : Bool ↦ if b then y else x
  have hi : Function.Injective e := by
    intro b c
    cases b <;> cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, imp_self, e, hn.symm,
      hn, Bool.true_eq_false]
  exact ⟨⟨e, hi⟩, fun b ↦ by cases b <;> assumption⟩

theorem fixingSubgroup_le_of_splitsAt (hEF : E ≤ F)
    (h : ∀ᶠ n in cofinite, SplitsAt E.fixingSubgroup n → SplitsAt F.fixingSubgroup n) :
    E.fixingSubgroup ≤ F.fixingSubgroup := by
  let _ := (inclusion hEF).toAlgebra
  have : IsScalarTower (𝓞 E) (𝓞 F) (𝓞 A) := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨p, hp, hu, h, ht⟩ := exists_free_test_prime E F h
  have hE := splitsAt_of_prime_norm p hp hu
  exact fun g hg ↦ Classical.byContradiction fun hn ↦ ht (two_lifts p hp hE (h hE) hg hn)

omit [IsGalois ℚ A] in
/-- The core of a subgroup contains all decomposition groups over `n` as
soon as the subgroup does, by conjugating primes. -/
theorem SplitsAt.normalCore {M : Subgroup Gal(A/ℚ)} {n : ℕ} (h : SplitsAt M n) :
    SplitsAt M.normalCore n := by
  intro P hp hn x hx g
  apply h (g • P) inferInstance (by rwa [Ideal.under_smul])
  rw [mem_stabilizer_iff, mul_smul, inv_smul_smul, mul_smul, mem_stabilizer_iff.mp hx]

private theorem fixed_finite (N : OpenNormalSubgroup Gal(A/ℚ)) :
    ∃ K : IntermediateField ℚ A, NumberField K ∧ IsGalois ℚ K ∧
      K.fixingSubgroup = N.toSubgroup := by
  let H : ClosedSubgroup Gal(A/ℚ) := ⟨N.toSubgroup, N.isClosed⟩
  have he : (fixedField N.toSubgroup).fixingSubgroup = N.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have hf := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois
    (fixedField N.toSubgroup)).mp (by rw [he]; exact ⟨N.isOpen, N.isNormal'⟩)
  exact ⟨_, { to_finiteDimensional := hf.1 }, hf.2, he⟩

/-- Weak prime containment over ℚ, for an arbitrary open subgroup on the right. -/
theorem le_of_splitsAt (M : OpenNormalSubgroup Gal(A/ℚ)) (U : OpenSubgroup Gal(A/ℚ))
    (h : ∀ᶠ n in cofinite, SplitsAt M.toSubgroup n → SplitsAt U.toSubgroup n) :
    M.toSubgroup ≤ U.toSubgroup := by
  have : U.toSubgroup.FiniteIndex := U.finiteIndex_of_finite_quotient
  let V : OpenNormalSubgroup Gal(A/ℚ) :=
    { toSubgroup := U.toSubgroup.normalCore
      isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed U.isClosed) }
  obtain ⟨E, _, _, hE⟩ := fixed_finite M
  obtain ⟨F, _, _, hF⟩ := fixed_finite (M ⊓ V)
  have hEF : E ≤ F := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, ← InfiniteGalois.fixedField_fixingSubgroup F,
      hE, hF]
    intro x hx
    exact (mem_fixedField_iff _ _).mpr fun g hg ↦ (mem_fixedField_iff _ _).mp hx g hg.1
  suffices E.fixingSubgroup ≤ F.fixingSubgroup by
    rw [hE, hF] at this
    exact fun g hg ↦ U.normalCore_le (this hg).2
  apply fixingSubgroup_le_of_splitsAt hEF
  rw [hE, hF]
  filter_upwards [h] with n hn hM
  exact fun P hp hP x hx ↦ ⟨hM P hp hP hx, (hn hM).normalCore P hp hP hx⟩

end Nyll.NeukirchUchida.Splitting
