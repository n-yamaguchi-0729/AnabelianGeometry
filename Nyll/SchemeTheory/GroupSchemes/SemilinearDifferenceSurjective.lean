/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ArtinSchreier.SemilinearDifferenceVectorGroup

/-!
# Surjectivity of finite-dimensional semilinear Frobenius differences

The actual polynomial group morphism is etale. The intersection of two
translated open images supplies rational preimages, and the affine
Spec correspondence returns their original coordinates in the base field.
The matrix is arbitrary; this includes the nonordinary case needed in
positive-characteristic coherent cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory MvPolynomial
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.GroupSchemes

universe u

variable {K : Type u} [CommRing K] (n : ℕ)

/-- A coordinate tuple over the original base ring gives its literal spectrum point. -/
def vectorRationalPoint (x : Fin n → K) :
    Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ (vectorGroup K n).X :=
  Over.homMk (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom)) (by
    change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (C : K →+* MvPolynomial (Fin n) K)) = 𝟙 _
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (C : K →+* MvPolynomial (Fin n) K) ≫
        CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom = 𝟙 (CommRingCat.of K) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact MvPolynomial.aeval_C x a
    rw [h, Spec.map_id])

/-- The affine correspondence reads the original coordinates of a rational point. -/
def vectorRationalPointAlgHom
    (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ (vectorGroup K n).X) :
    MvPolynomial (Fin n) K →ₐ[K] K :=
  { toRingHom := (Spec.preimage x.left).hom
    commutes' := by
      intro a
      have h : CommRingCat.ofHom (C : K →+* MvPolynomial (Fin n) K) ≫
          Spec.preimage x.left = 𝟙 (CommRingCat.of K) := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_id]
        have hs := Spec.map_preimage (show Spec (CommRingCat.of K) ⟶
          Spec (CommRingCat.of (MvPolynomial (Fin n) K)) from x.left)
        exact (congrArg (fun q : Spec (CommRingCat.of K) ⟶
          Spec (CommRingCat.of (MvPolynomial (Fin n) K)) =>
            q ≫ Spec.map (CommRingCat.ofHom (C : K →+* MvPolynomial (Fin n) K)))
              hs).trans x.w
      exact ConcreteCategory.congr_hom h a }

/-- Every semilinear matrix Frobenius difference is surjective over an algebraically
closed field, with no nondegeneracy assumption on the matrix. -/
theorem matrixFrobeniusDifference_surjective
    {K : Type u} [Field K] [IsAlgClosed K] (n p : ℕ) [Fact p.Prime]
    (hp : (p : K) = 0) (A : Fin n → Fin n → K) :
    Function.Surjective (ArtinSchreierTheory.matrixFrobeniusDifference p A) := by
  let G := vectorGroup K n
  let f := matrixFrobeniusVectorHom n p A hp
  have : Etale f.hom.hom.hom.left := matrixFrobeniusVectorHom_etale n p A hp
  have : PreirreducibleSpace G.X.left :=
    inferInstanceAs (PreirreducibleSpace (Spec (CommRingCat.of (MvPolynomial (Fin n) K))))
  have hsurj := pointMap_surjective_of_etale_of_preirreducible G G f
  intro b
  obtain ⟨x, hx⟩ := hsurj (vectorRationalPoint n b)
  let g := vectorRationalPointAlgHom n x
  have hcomp : g.toRingHom.comp
      (ArtinSchreierTheory.matrixFrobeniusPolynomialMap p A).toRingHom =
      (MvPolynomial.aeval b).toRingHom := by
    have h : CommRingCat.ofHom
        (ArtinSchreierTheory.matrixFrobeniusPolynomialMap p A).toRingHom ≫
        CommRingCat.ofHom g.toRingHom =
        CommRingCat.ofHom (MvPolynomial.aeval b).toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_comp]
      change Spec.map (Spec.preimage x.left) ≫
        (matrixFrobeniusVectorMorphism n p A).left = (vectorRationalPoint n b).left
      have hs := Spec.map_preimage (show Spec (CommRingCat.of K) ⟶
        Spec (CommRingCat.of (MvPolynomial (Fin n) K)) from x.left)
      exact (congrArg (fun q : Spec (CommRingCat.of K) ⟶
        Spec (CommRingCat.of (MvPolynomial (Fin n) K)) =>
          q ≫ (matrixFrobeniusVectorMorphism n p A).left) hs).trans
            (congrArg (fun h => h.left) hx)
    exact congrArg CommRingCat.Hom.hom h
  refine ⟨fun i => g (X i), ?_⟩
  have h := ArtinSchreierTheory.matrixFrobeniusPolynomial_comp_solution p A
    (MvPolynomial.aeval b).toRingHom g.toRingHom hcomp
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Algebra.algebraMap_self_apply] using h

end AlgebraicGeometry.GroupSchemes
