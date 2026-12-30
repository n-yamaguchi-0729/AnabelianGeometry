/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Equations for isomorphisms of marked affine charts -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.WeightFiltration

open MvPolynomial

/-- Polynomial equations in the images of generators and inverse images determine
the actual marked algebra isomorphism. The markings are evaluations at the
sections which lie in the two affine punctured charts. -/
theorem existsUnique_markedAlgEquiv_of_presentation_equations
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {I J Marks : Type*} (a : I → A) (b : J → B)
    (ra : Finset (MvPolynomial I R)) (rb : Finset (MvPolynomial J R))
    (ha : Function.Surjective (aeval a : MvPolynomial I R →ₐ[R] A))
    (hb : Function.Surjective (aeval b : MvPolynomial J R →ₐ[R] B))
    (hka : RingHom.ker (aeval a : MvPolynomial I R →ₐ[R] A).toRingHom = Ideal.span (↑ra))
    (hkb : RingHom.ker (aeval b : MvPolynomial J R →ₐ[R] B).toRingHom = Ideal.span (↑rb))
    (p : Marks → A →ₐ[R] R) (q : Marks → B →ₐ[R] R)
    (u : I → B) (v : J → A)
    (U : I → MvPolynomial J R) (V : J → MvPolynomial I R)
    (hU : ∀ i, aeval b (U i) = u i) (hV : ∀ j, aeval a (V j) = v j)
    (hra : ∀ x ∈ ra, aeval u x = 0) (hrb : ∀ y ∈ rb, aeval v y = 0)
    (hvu : ∀ i, aeval v (U i) = a i) (huv : ∀ j, aeval u (V j) = b j)
    (hmarks : ∀ m i, q m (u i) = p m (a i)) :
    ∃! e : A ≃ₐ[R] B,
      (∀ i, e (a i) = u i) ∧ (∀ j, e.symm (b j) = v j) ∧
        ∀ m, (q m).comp e.toAlgHom = p m := by
  have hku : RingHom.ker (aeval a : MvPolynomial I R →ₐ[R] A).toRingHom ≤
      RingHom.ker (aeval u : MvPolynomial I R →ₐ[R] B).toRingHom := by
    rw [hka, Ideal.span_le]
    exact fun x hx => RingHom.mem_ker.mpr (hra x hx)
  have hkv : RingHom.ker (aeval b : MvPolynomial J R →ₐ[R] B).toRingHom ≤
      RingHom.ker (aeval v : MvPolynomial J R →ₐ[R] A).toRingHom := by
    rw [hkb, Ideal.span_le]
    exact fun y hy => RingHom.mem_ker.mpr (hrb y hy)
  let f := AlgHom.liftOfSurjective (aeval a) ha (aeval u) hku
  let g := AlgHom.liftOfSurjective (aeval b) hb (aeval v) hkv
  have hf : f.comp (aeval a) = aeval u :=
    AlgHom.liftOfSurjective_comp (aeval a) ha (aeval u) hku
  have hg : g.comp (aeval b) = aeval v :=
    AlgHom.liftOfSurjective_comp (aeval b) hb (aeval v) hkv
  have hfa (i : I) : f (a i) = u i := by
    simpa only [AlgHom.comp_apply, aeval_X] using DFunLike.congr_fun hf (X i)
  have hgb (j : J) : g (b j) = v j := by
    simpa only [AlgHom.comp_apply, aeval_X] using DFunLike.congr_fun hg (X j)
  have hgf : g.comp f = AlgHom.id R A := by
    have heq : (g.comp f).comp (aeval a) = aeval a := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, aeval_X, hfa]
      rw [← hU i]
      exact (DFunLike.congr_fun hg (U i)).trans (hvu i)
    apply AlgHom.ext
    intro z
    obtain ⟨x, rfl⟩ := ha z
    exact DFunLike.congr_fun heq x
  have hfg : f.comp g = AlgHom.id R B := by
    have heq : (f.comp g).comp (aeval b) = aeval b := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, aeval_X, hgb]
      rw [← hV j]
      exact (DFunLike.congr_fun hf (V j)).trans (huv j)
    apply AlgHom.ext
    intro z
    obtain ⟨y, rfl⟩ := hb z
    exact DFunLike.congr_fun heq y
  let e := AlgEquiv.ofAlgHom f g hfg hgf
  refine ⟨e, ⟨hfa, hgb, ?_⟩, ?_⟩
  · intro m
    have heq : ((q m).comp f).comp (aeval a) = (p m).comp (aeval a) := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa only [AlgHom.comp_apply, aeval_X, hfa] using hmarks m i
    apply AlgHom.ext
    intro z
    obtain ⟨x, rfl⟩ := ha z
    exact DFunLike.congr_fun heq x
  · intro e' he'
    have heq : e'.toAlgHom.comp (aeval a) = f.comp (aeval a) := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa only [AlgHom.comp_apply, aeval_X, AlgEquiv.coe_toAlgHom, hfa] using he'.1 i
    apply AlgEquiv.ext
    intro z
    obtain ⟨x, rfl⟩ := ha z
    exact DFunLike.congr_fun heq x

end AnabelianGeometry.WeightFiltration
