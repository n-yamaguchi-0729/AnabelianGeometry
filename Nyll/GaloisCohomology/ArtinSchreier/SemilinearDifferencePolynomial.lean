/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ArtinSchreier.SemilinearDifferenceInfinitesimal
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The actual polynomial map of a semilinear Frobenius difference

The polynomial endomorphism has coordinates `A X^p - X`. Its algebra homomorphisms are the
actual solutions of that equation. The unique square-zero correction proves formal
etaleness; no invertibility of the matrix is needed.
-/

@[expose] public section

noncomputable section

namespace ArtinSchreierTheory

open scoped BigOperators
open MvPolynomial

variable {ι K B : Type*} [Fintype ι] [CommRing K] [CommRing B]

/-- The original coordinate-ring map of `x ↦ A x^p - x`. -/
def matrixFrobeniusPolynomialMap (p : ℕ) (A : ι → ι → K) :
    MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  MvPolynomial.aeval (fun i => ∑ j, C (A i j) * X j ^ p - X i)

theorem matrixFrobeniusPolynomialMap_C (p : ℕ) (A : ι → ι → K) (a : K) :
    matrixFrobeniusPolynomialMap p A (C a) = C a := by
  exact MvPolynomial.aeval_C _ _

theorem matrixFrobeniusPolynomialMap_X (p : ℕ) (A : ι → ι → K) (i : ι) :
    matrixFrobeniusPolynomialMap p A (X i) = ∑ j, C (A i j) * X j ^ p - X i := by
  exact MvPolynomial.aeval_X _ _

/-- A homomorphism over the polynomial map has the required coefficient restriction. -/
theorem matrixFrobeniusPolynomial_comp_C (p : ℕ) (A : ι → ι → K)
    (β g : MvPolynomial ι K →+* B)
    (hg : g.comp (matrixFrobeniusPolynomialMap p A).toRingHom = β) (a : K) :
    g (C a) = β (C a) := by
  have h := RingHom.congr_fun hg (C a)
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, matrixFrobeniusPolynomialMap_C] using h

/-- Such a homomorphism is an actual solution on its variable values. -/
theorem matrixFrobeniusPolynomial_comp_solution (p : ℕ) (A : ι → ι → K)
    (β g : MvPolynomial ι K →+* B)
    (hg : g.comp (matrixFrobeniusPolynomialMap p A).toRingHom = β) :
    matrixFrobeniusDifference p (fun i j => β (C (A i j))) (fun i => g (X i)) =
      fun i => β (X i) := by
  funext i
  have h := RingHom.congr_fun hg (X i)
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    matrixFrobeniusPolynomialMap_X, map_sub, map_sum, map_mul, map_pow,
    matrixFrobeniusPolynomial_comp_C p A β g hg, matrixFrobeniusDifference] using h

/-- A solution defines the original polynomial evaluation homomorphism. -/
def matrixFrobeniusSolutionHom (β : MvPolynomial ι K →+* B) (x : ι → B) :
    MvPolynomial ι K →+* B :=
  MvPolynomial.eval₂Hom (β.comp C) x

/-- The solution equation is precisely compatibility with the polynomial base map. -/
theorem matrixFrobeniusSolutionHom_comp (p : ℕ) (A : ι → ι → K)
    (β : MvPolynomial ι K →+* B) (x : ι → B)
    (hx : matrixFrobeniusDifference p (fun i j => β (C (A i j))) x =
      fun i => β (X i)) :
    (matrixFrobeniusSolutionHom β x).comp
      (matrixFrobeniusPolynomialMap p A).toRingHom = β := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      matrixFrobeniusPolynomialMap_C, matrixFrobeniusSolutionHom, eval₂Hom_C]
  · intro i
    have h := congrFun hx i
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      matrixFrobeniusPolynomialMap_X, matrixFrobeniusSolutionHom, map_sub,
      map_sum, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X', matrixFrobeniusDifference] using h

/-- The polynomial map is formally etale, by the explicit unique infinitesimal lift. -/
theorem matrixFrobeniusPolynomialMap_formallyEtale (p : ℕ) [Fact p.Prime]
    (hp : (p : K) = 0) (A : ι → ι → K) :
    letI := (matrixFrobeniusPolynomialMap p A).toRingHom.toAlgebra
    Algebra.FormallyEtale (MvPolynomial ι K) (MvPolynomial ι K) := by
  let := (matrixFrobeniusPolynomialMap p A).toRingHom.toAlgebra
  apply Algebra.FormallyEtale.iff_comp_bijective.mpr
  intro B _ _ I hI
  let β : MvPolynomial ι K →+* B := algebraMap _ _
  let A' : ι → ι → B := fun i j => β (C (A i j))
  let b : ι → B := fun i => β (X i)
  have hpB : (p : B) = 0 := by
    rw [← map_natCast (β.comp C) p, hp, map_zero]
  have hcomp (g : MvPolynomial ι K →ₐ[MvPolynomial ι K] B) :
      g.toRingHom.comp (matrixFrobeniusPolynomialMap p A).toRingHom = β := by
    apply RingHom.ext
    intro q
    exact g.commutes q
  constructor
  · intro g₁ g₂ hg
    let x : ι → B := fun i => g₂ (X i)
    have hx : matrixFrobeniusDifference p A' x = b :=
      matrixFrobeniusPolynomial_comp_solution p A β g₂.toRingHom (hcomp g₂)
    obtain ⟨y, _, hu⟩ := existsUnique_matrixFrobeniusDifference_lift p hpB A' I hI b x
      (fun i => by rw [congrFun hx i, sub_self]; exact I.zero_mem)
    have h₁ : (fun i => g₁ (X i)) = y := by
      apply hu
      refine ⟨?_, matrixFrobeniusPolynomial_comp_solution p A β g₁.toRingHom (hcomp g₁)⟩
      intro i
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
      exact AlgHom.congr_fun hg (X i)
    have h₂ : x = y := by
      apply hu
      exact ⟨fun i => by rw [sub_self]; exact I.zero_mem, hx⟩
    apply AlgHom.ext
    have heq : g₁.toRingHom = g₂.toRingHom := MvPolynomial.ringHom_ext
      (fun a => (matrixFrobeniusPolynomial_comp_C p A β g₁.toRingHom (hcomp g₁) a).trans
        (matrixFrobeniusPolynomial_comp_C p A β g₂.toRingHom (hcomp g₂) a).symm)
      (fun i => congrFun (h₁.trans h₂.symm) i)
    intro q
    exact RingHom.congr_fun heq q
  · intro g₀
    choose x hx using fun i => Ideal.Quotient.mk_surjective (g₀ (X i))
    have hg₀ : g₀.toRingHom.comp (matrixFrobeniusPolynomialMap p A).toRingHom =
        (Ideal.Quotient.mk I).comp β := by
      apply RingHom.ext
      intro q
      exact g₀.commutes q
    have hsol := matrixFrobeniusPolynomial_comp_solution p A
      ((Ideal.Quotient.mk I).comp β) g₀.toRingHom hg₀
    have herr (i : ι) : matrixFrobeniusDifference p A' x i - b i ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, matrixFrobeniusDifference_map]
      simp only [hx]
      exact sub_eq_zero.mpr (congrFun hsol i)
    obtain ⟨y, hy, _⟩ := existsUnique_matrixFrobeniusDifference_lift p hpB A' I hI b x herr
    let g : MvPolynomial ι K →ₐ[MvPolynomial ι K] B :=
      { toRingHom := matrixFrobeniusSolutionHom β y
        commutes' := fun q => RingHom.congr_fun
          (matrixFrobeniusSolutionHom_comp p A β y hy.2) q }
    refine ⟨g, ?_⟩
    apply AlgHom.ext
    have heq : ((Ideal.Quotient.mkₐ (MvPolynomial ι K) I).comp g).toRingHom =
        g₀.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change Ideal.Quotient.mk I (matrixFrobeniusSolutionHom β y (C a)) = g₀ (C a)
        rw [matrixFrobeniusSolutionHom, eval₂Hom_C]
        exact (matrixFrobeniusPolynomial_comp_C p A
          ((Ideal.Quotient.mk I).comp β) g₀.toRingHom hg₀ a).symm
      · intro i
        change Ideal.Quotient.mk I (matrixFrobeniusSolutionHom β y (X i)) = g₀ (X i)
        rw [matrixFrobeniusSolutionHom, eval₂Hom_X', ← hx i]
        exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (hy.1 i)
    intro q
    exact RingHom.congr_fun heq q

end ArtinSchreierTheory
