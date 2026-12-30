/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralMarkedDeltaResidueTower
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedNativeParameterChartTransport

/-! # Transfer of the literal parameter algebra to the original residue chart -/

public section

noncomputable section

open MvPolynomial

open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- Transport a chosen direct chart and its residue chart to the native
coordinates. The same tensor parameter presentation keeps the two evaluation
maps and the independence of the same higher coefficient functions. -/
theorem exists_markedDeltaNativeChart_of_directCharts
    {R S A k B DA Dk NA Nk I J M : Type}
    [CommRing R] [CommRing S] [CommRing A] [Field k] [CommRing B]
    [CommRing DA] [CommRing Dk] [CommRing NA] [CommRing Nk]
    [Algebra R S] [Algebra R B] [Algebra S A] [Algebra S k]
    [Algebra A DA] [Algebra A NA] [Algebra k Dk] [Algebra k Nk]
    [Algebra A Dk] [Algebra A Nk] [Algebra S DA] [Algebra S NA]
    [IsScalarTower S A DA] [IsScalarTower S A NA]
    (a : I → B) (u : J → B) (r : Finset (MvPolynomial I R))
    (g : S ⊗[R] B →ₐ[S] DA) (f : DA →ₐ[A] Dk) (f₀ : NA →ₐ[A] Nk)
    (e : DA ≃ₐ[A] NA) (e₀ : Dk ≃ₐ[k] Nk)
    (he : ∀ z, f₀ (e z) = e₀ (f z))
    (v : M → B →ₐ[R] R)
    (p : M → DA →ₐ[A] A) (p₀ : M → NA →ₐ[A] A)
    (q : M → Dk →ₐ[k] k) (q₀ : M → Nk →ₐ[k] k)
    (hEval : ∀ m z, p₀ m (e z) = p m z)
    (hEval₀ : ∀ m z, q₀ m (e₀ z) = q m z) :
    let inc : B →ₐ[R] S ⊗[R] B := markedDeltaCoefficientInclusion
    let rel := markedDeltaCoefficientRelations (S := S) r
    let m (i : M) := markedDeltaCoefficientMark (v i) (S := S)
    let presentation := (aeval (g ∘ inc ∘ a) : MvPolynomial I A →ₐ[A] DA)
    Function.Surjective presentation →
    RingHom.ker presentation.toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap S A) '' (↑rel : Set (MvPolynomial I S))) →
    (∀ i z, p i (g z) = algebraMap S A (m i z)) →
    (∀ i z, q i (f (g z)) = algebraMap S k (m i z)) →
    LinearIndependent A (g ∘ inc ∘ u) →
    LinearIndependent k (f ∘ g ∘ inc ∘ u) →
    ∃ g₀ : S ⊗[R] B →ₐ[S] NA,
      let P₀ := (aeval (g₀ ∘ inc ∘ a) : MvPolynomial I A →ₐ[A] NA)
      (∀ z, g₀ z = e (g z)) ∧ (∀ z, f₀ (g₀ z) = e₀ (f (g z))) ∧
      Function.Surjective P₀ ∧ RingHom.ker P₀.toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap S A) '' (↑rel : Set (MvPolynomial I S))) ∧
      (∀ i z, p₀ i (g₀ z) = algebraMap S A (m i z)) ∧
      (∀ i z, q₀ i (f₀ (g₀ z)) = algebraMap S k (m i z)) ∧
      LinearIndependent A (g₀ ∘ inc ∘ u) ∧ LinearIndependent k (f₀ ∘ g₀ ∘ inc ∘ u) := by
  intro inc rel m presentation hSurj hKer hp hq hInd hInd₀
  let g₀ := (e.toAlgHom.restrictScalars S).comp g
  have hg (z : S ⊗[R] B) : g₀ z = e (g z) := rfl
  have hReduce (z : S ⊗[R] B) : f₀ (g₀ z) = e₀ (f (g z)) := he (g z)
  obtain ⟨hGen, hRel⟩ := markedChart_presentation_of_algEquiv e (g ∘ inc ∘ a) hSurj
  refine ⟨g₀, hg, hReduce, hGen, hRel.trans hKer, ?_, ?_, ?_, ?_⟩
  · intro i z
    exact (hEval i (g z)).trans (hp i z)
  · intro i z
    exact (congrArg (q₀ i) (hReduce z)).trans ((hEval₀ i (f (g z))).trans (hq i z))
  · exact hInd.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  · have hFunctions : f₀ ∘ g₀ ∘ inc ∘ u = e₀ ∘ f ∘ g ∘ inc ∘ u :=
      funext fun j => hReduce (inc (u j))
    rw [hFunctions]
    exact hInd₀.map' e₀.toLinearMap (LinearMap.ker_eq_bot.mpr e₀.injective)

end AnabelianGeometry.WeightFiltration
