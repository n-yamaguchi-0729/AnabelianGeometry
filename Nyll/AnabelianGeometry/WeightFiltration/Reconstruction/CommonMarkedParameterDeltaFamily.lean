/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CommonFiniteTypeAffineCoefficientImage
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterPermutation
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Common coefficient rings for marked parameter algebras -/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- The actual parameter rings of a finite family of marked matches can all
be base changed to a single number-field coefficient ring. That ring also
receives any separately chosen higher-basis localizations. The comparison
retains the specified original maps into the number field. -/
theorem exists_common_fg_markedParameterDeltaFamily
    (K : Type) [Field K] [NumberField K] (T₀ : Subalgebra ℤ K) (hT₀ : T₀.FG)
    {I H : Type} [Finite I] [Finite H]
    (R : I → Type) (C : H → Type) (D : I → Type)
    [∀ i, CommRing (R i)] [∀ j, CommRing (C j)] [∀ i, CommRing (D i)]
    [∀ i, Algebra T₀ (R i)] [∀ j, Algebra T₀ (C j)] [∀ i, Algebra (R i) (D i)]
    [∀ i, Algebra.FiniteType T₀ (R i)] [∀ j, Algebra.FiniteType T₀ (C j)]
    [∀ i, Algebra.FiniteType (R i) (D i)]
    (f : ∀ i, R i →ₐ[T₀] K) (g : ∀ j, C j →ₐ[T₀] K)
    (hGeneric : let _ : ∀ i, Algebra (R i) K := fun i => (f i).toRingHom.toAlgebra
      ∀ i, Module.Finite K (K ⊗[R i] D i) ∧ Algebra.Etale K (K ⊗[R i] D i)) :
    ∃ (T : Subalgebra ℤ K) (hT₀T : T₀ ≤ T), T.FG ∧ IsFractionRing T K ∧
      let _ : Algebra T₀ T := (Subalgebra.inclusion hT₀T).toRingHom.toAlgebra
      ∃ (e : ∀ i, R i →ₐ[T₀] T) (eHigh : ∀ j, C j →ₐ[T₀] T),
        (∀ i x, ((e i x : T) : K) = f i x) ∧ (∀ j x, ((eHigh j x : T) : K) = g j x) ∧
        (∀ j i (a : C j →ₐ[T₀] R i), (f i).comp a = g j → (e i).comp a = eHigh j) ∧
        let _ : ∀ i, Algebra (R i) T := fun i => (e i).toRingHom.toAlgebra
        let Δ (i : I) := T ⊗[R i] D i
        ∀ i, Algebra.FiniteType T (Δ i) ∧
          Module.Finite K (K ⊗[T] Δ i) ∧ Algebra.Etale K (K ⊗[T] Δ i) := by
  let B : I ⊕ H → Type := Sum.elim R C
  let : ∀ i, CommRing (B i) := fun i => by cases i <;> dsimp [B] <;> infer_instance
  let : ∀ i, Algebra T₀ (B i) := fun i => by cases i <;> dsimp [B] <;> infer_instance
  let : ∀ i, Algebra.FiniteType T₀ (B i) := fun i => by cases i <;> dsimp [B] <;> infer_instance
  let maps : ∀ i, B i →ₐ[T₀] K
    | .inl i => f i
    | .inr j => g j
  obtain ⟨T, hT₀T, hT, hFracT, b, hb⟩ :=
    exists_fg_numberField_coefficientRing_containing_algebraImages K T₀ hT₀ B maps
  let : Algebra T₀ T := (Subalgebra.inclusion hT₀T).toRingHom.toAlgebra
  let e (i : I) : R i →ₐ[T₀] T := b (.inl i)
  let eHigh (j : H) : C j →ₐ[T₀] T := b (.inr j)
  have he (i : I) (x : R i) : ((e i x : T) : K) = f i x := hb (.inl i) x
  have heHigh (j : H) (x : C j) : ((eHigh j x : T) : K) = g j x := hb (.inr j) x
  refine ⟨T, hT₀T, hT, hFracT, e, eHigh, he, heHigh, ?_, ?_⟩
  · intro j i a ha
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    exact (he i (a x)).trans ((DFunLike.congr_fun ha x).trans (heHigh j x).symm)
  · intro algebraRT Δ i
    let : Algebra (R i) K := (f i).toRingHom.toAlgebra
    let : IsScalarTower (R i) T K := IsScalarTower.of_algebraMap_eq fun x => (he i x).symm
    let E : (K ⊗[T] Δ i) ≃ₐ[K] (K ⊗[R i] D i) :=
      Algebra.TensorProduct.cancelBaseChange (R i) T K K (D i)
    let : Module.Finite K (K ⊗[R i] D i) := (hGeneric i).1
    let : Algebra.Etale K (K ⊗[R i] D i) := (hGeneric i).2
    exact ⟨Algebra.FiniteType.baseChange (R := R i) (A := D i) T,
      Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective,
      Algebra.Etale.of_equiv E.symm⟩

end AnabelianGeometry.WeightFiltration
