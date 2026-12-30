/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Obstructions

/-!
# Testing Hilbert points by root avoidance

An algebraically independent tuple is a Hilbert point as soon as the
denominator-cleared equations for the root obstructions all have no solution.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial IntermediateField

variable {ι I K E : Type*} [Field K] [Field E] [Algebra K E]

/-- A nonrational separable element gives an obstruction with a root in the
ambient field. -/
theorem exists_root_obstruction {x : ι → E} (hx : AlgebraicIndependent K x)
    {b : E} (hb : IsSeparable (adjoin K (Set.range x)) b) (hn : b ∉ adjoin K (Set.range x)) :
    ∃ p : (FractionRing (MvPolynomial ι K))[X], IsRootObstruction p ∧
      eval₂ (MvPolynomial.aeval x).toRingHom b
        (IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial ι K)) p) = 0 := by
  let A := adjoin K (Set.range x)
  let e := hx.aevalEquivField.toRingEquiv
  let p := (minpoly A b).map e.symm.toRingHom
  have ho : IsRootObstruction p := by
    refine ⟨(minpoly.monic hb.isIntegral).map _,
      (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.symm)).mpr (minpoly.irreducible
        hb.isIntegral), Polynomial.Separable.map hb, ?_⟩
    unfold p
    rw [natDegree_map, Ne, minpoly.natDegree_eq_one_iff]
    rintro ⟨a, rfl⟩
    exact hn a.property
  refine ⟨p, ho, ?_⟩
  let g := (algebraMap A E).comp e.toRingHom
  have hg : (MvPolynomial.aeval x (R := K)).toRingHom =
      g.comp (algebraMap _ (FractionRing (MvPolynomial ι K))) :=
    RingHom.ext fun a => (hx.aevalEquivField_algebraMap_apply_coe a).symm
  rw [hg]
  apply IsLocalization.integerNormalization_eval₂_eq_zero
  rw [eval₂_eq_eval_map, show p = (minpoly A b).map e.symm.toRingHom from rfl,
    Polynomial.map_map, show g.comp e.symm.toRingHom = algebraMap A E from
      RingHom.ext fun a => congrArg (algebraMap A E) (e.apply_symm_apply a),
    eval_map_algebraMap, minpoly.aeval]

/-- Evaluating a polynomial in a field of germs amounts to specializing
the parameters and the unknown at each index. -/
theorem eval₂_germTuple (D : Ultrafilter I) (x : I → ι → K) (b : I → K)
    (p : Polynomial (MvPolynomial ι K)) :
    eval₂ (MvPolynomial.aeval (germTuple D x)).toRingHom (Germ.coeRingHom D.toFilter b) p =
      Germ.coeRingHom D.toFilter fun j => eval₂ (MvPolynomial.eval (x j)) (b j) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add, hp, hq]
    rfl
  | monomial n a =>
    simp only [eval₂_monomial, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_germTuple]
    rw [← map_pow, ← map_mul]
    rfl

/-- Avoiding the linear factors of the specialized obstruction polynomials
gives a Hilbert point in the ultrapower. -/
theorem isHilbertPoint_of_avoidance {D : Ultrafilter I} {x : I → ι → K}
    (hx : AlgebraicIndependent K (germTuple D x))
    (h : ∀ p : (FractionRing (MvPolynomial ι K))[X], IsRootObstruction p →
      ∀ᶠ j in D.toFilter, ∀ b : K, eval₂ (MvPolynomial.eval (x j)) b
        (IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial ι K)) p) ≠ 0) :
    IsHilbertPoint K (germTuple D x) := by
  refine ⟨hx, ?_⟩
  intro b
  induction b using Germ.inductionOn with
  | _ f =>
    intro hb
    by_contra hn
    obtain ⟨p, hp, he⟩ := exists_root_obstruction hx hb hn
    exact ((germ_ne_zero_iff D _).mpr ((h p hp).mono fun j hj => hj (f j)))
      ((eval₂_germTuple D x f _).symm.trans he)

end HilbertianFields
