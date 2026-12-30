/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralMarkedDeltaActualGeometry

/-! # The actual tensor coefficient presentation through a residue tower -/

public section

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- Extending the lower coefficient chart to the chosen scalar ring commutes
with its actual reduction to the residue chart. The single extended lower
map thus supplies both sets of evaluations of the parameter variables. -/
theorem exists_markedDeltaScalarChartResidueTower
    {R S A k B BA Bk I M : Type}
    [CommRing R] [CommRing S] [CommRing A] [Field k]
    [CommRing B] [CommRing BA] [CommRing Bk]
    [Algebra R S] [Algebra R A] [Algebra R k] [Algebra S A] [Algebra S k] [Algebra A k]
    [IsScalarTower R S A] [IsScalarTower S A k] [IsScalarTower R S k]
    [Algebra R B] [Algebra R BA] [Algebra R Bk]
    [Algebra S BA] [Algebra S Bk] [Algebra A BA] [Algebra A Bk] [Algebra k Bk]
    [IsScalarTower R S BA] [IsScalarTower S A BA] [IsScalarTower S A Bk]
    [IsScalarTower R S Bk] [IsScalarTower S k Bk]
    (a : I → B) (r : Finset (MvPolynomial I R))
    (gA : B →ₐ[R] BA) (gk : B →ₐ[R] Bk) (f : BA →ₐ[A] Bk)
    (hReduce : ∀ z, f (gA z) = gk z)
    (p : M → B →ₐ[R] R) (pA : M → BA →ₐ[A] A) (pk : M → Bk →ₐ[k] k)
    (hSurj : Function.Surjective (aeval (gA ∘ a) : MvPolynomial I A →ₐ[A] BA))
    (hKer : RingHom.ker (aeval (gA ∘ a) : MvPolynomial I A →ₐ[A] BA).toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R A) '' (↑r : Set (MvPolynomial I R))))
    (hMarkA : ∀ m z, pA m (gA z) = algebraMap R A (p m z))
    (hMarkk : ∀ m z, pk m (gk z) = algebraMap R k (p m z)) :
    let inc : B →ₐ[R] S ⊗[R] B := markedDeltaCoefficientInclusion
    ∃ g : S ⊗[R] B →ₐ[S] BA,
      (∀ z, g (inc z) = gA z) ∧ (∀ z, f (g (inc z)) = gk z) ∧
      Function.Surjective (aeval (g ∘ inc ∘ a) : MvPolynomial I A →ₐ[A] BA) ∧
      RingHom.ker (aeval (g ∘ inc ∘ a) : MvPolynomial I A →ₐ[A] BA).toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap S A) ''
          (↑(markedDeltaCoefficientRelations (S := S) r) : Set (MvPolynomial I S))) ∧
      (∀ m z, pA m (g z) = algebraMap S A (markedDeltaCoefficientMark (p m) z)) ∧
      (∀ m z, pk m (f (g z)) = algebraMap S k (markedDeltaCoefficientMark (p m) z)) := by
  intro inc
  obtain ⟨g, hA, hGen, hRelations, hEval⟩ :=
    exists_markedDeltaScalarChartData (S := S) a r gA p pA hSurj hKer hMarkA
  have hG (z : B) : f (g (inc z)) = gk z :=
    (congrArg f (hA z)).trans (hReduce z)
  refine ⟨g, hA, hG, hGen, hRelations, hEval, fun m z => ?_⟩
  let F : S ⊗[R] B →ₐ[S] k := ((pk m).restrictScalars S).comp
    ((f.restrictScalars S).comp g)
  let P : S ⊗[R] B →ₐ[S] k := (Algebra.ofId S k).comp (markedDeltaCoefficientMark (p m))
  have h : F = P := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro w
    change pk m (f (g (inc w))) = algebraMap S k (markedDeltaCoefficientMark (p m) (inc w))
    rw [hG, hMarkk, markedDeltaCoefficientMark]
    change _ = algebraMap S k (((Algebra.ofId R S).comp (p m)).liftEquiv R S B S
      ((1 : S) ⊗ₜ[R] w))
    rw [AlgHom.liftEquiv_tmul, one_smul]
    exact IsScalarTower.algebraMap_apply R S k (p m w)
  exact DFunLike.congr_fun h z

end AnabelianGeometry.WeightFiltration
