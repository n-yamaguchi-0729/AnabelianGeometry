/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CommonMarkedParameterDeltaFamily
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineIsomParameter

/-! # Common models for marked equation quotients -/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- One common coefficient ring for the literal scalar equations of all
marked matches and their higher-basis stages. For the match `i`, the algebra
is the actual quotient by `equations i`, then scalar-extended to the common
ring. Its geometric rigidity proof transfers to that same algebra. -/
theorem exists_common_fg_markedEquationDeltaFamily
    (K : Type) [Field K] [NumberField K] (T₀ : Subalgebra ℤ K) (hT₀ : T₀.FG)
    {I H : Type} [Finite I] [Finite H]
    (R : I → Type) (C : H → Type) (V E : I → Type) [∀ i, Finite (V i)]
    [∀ i, CommRing (R i)] [∀ j, CommRing (C j)]
    [∀ i, Algebra T₀ (R i)] [∀ j, Algebra T₀ (C j)]
    [∀ i, Algebra.FiniteType T₀ (R i)] [∀ j, Algebra.FiniteType T₀ (C j)]
    (equations : ∀ i, E i → MvPolynomial (V i) (R i))
    (f : ∀ i, R i →ₐ[T₀] K) (g : ∀ j, C j →ₐ[T₀] K)
    (hGeneric : let _ : ∀ i, Algebra (R i) K := fun i => (f i).toRingHom.toAlgebra
      let D (i : I) := MvPolynomial (V i) (R i) ⧸ markedIsomEquationIdeal (equations i)
      ∀ i, Module.Finite K (K ⊗[R i] D i) ∧ Algebra.Etale K (K ⊗[R i] D i)) :
    let D (i : I) := MvPolynomial (V i) (R i) ⧸ markedIsomEquationIdeal (equations i)
    let _ : ∀ i, CommRing (D i) := fun i =>
      inferInstanceAs (CommRing (MvPolynomial (V i) (R i) ⧸ markedIsomEquationIdeal (equations i)))
    let _ : ∀ i, Algebra (R i) (D i) := fun i =>
      inferInstanceAs (Algebra (R i)
        (MvPolynomial (V i) (R i) ⧸ markedIsomEquationIdeal (equations i)))
    ∃ (T : Subalgebra ℤ K) (hT₀T : T₀ ≤ T), T.FG ∧ IsFractionRing T K ∧
      let _ : Algebra T₀ T := (Subalgebra.inclusion hT₀T).toRingHom.toAlgebra
      ∃ (e : ∀ i, R i →ₐ[T₀] T) (eHigh : ∀ j, C j →ₐ[T₀] T),
        (∀ i x, ((e i x : T) : K) = f i x) ∧ (∀ j x, ((eHigh j x : T) : K) = g j x) ∧
        (∀ j i (a : C j →ₐ[T₀] R i), (f i).comp a = g j → (e i).comp a = eHigh j) ∧
        let _ : ∀ i, Algebra (R i) T := fun i => (e i).toRingHom.toAlgebra
        let Δ (i : I) := T ⊗[R i] D i
        let _ : ∀ i, CommRing (Δ i) := fun i => inferInstanceAs (CommRing (T ⊗[R i] D i))
        let _ : ∀ i, Algebra T (Δ i) := fun i => inferInstanceAs (Algebra T (T ⊗[R i] D i))
        ∀ i, Algebra.FiniteType T (Δ i) ∧
          Module.Finite K (K ⊗[T] Δ i) ∧ Algebra.Etale K (K ⊗[T] Δ i) := by
  intro D hRing hAlg
  let : ∀ i, Algebra.FiniteType (R i) (D i) := fun i =>
    Algebra.FiniteType.quotient (R i) (markedIsomEquationIdeal (equations i))
  exact exists_common_fg_markedParameterDeltaFamily K T₀ hT₀ R C D f g hGeneric

end AnabelianGeometry.WeightFiltration
