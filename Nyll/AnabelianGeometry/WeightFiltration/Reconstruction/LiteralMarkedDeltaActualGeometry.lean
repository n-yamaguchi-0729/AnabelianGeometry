/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralMarkedDeltaFamily
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.CommonNormalizedLowCharts
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterActualGenericCharts

/-! # Actual geometric charts for literal marked isomorphism equations -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- Each matching contributes one finite coefficient system on each side. -/
abbrev MarkedDeltaEquationSide (M N : Type) := (M ≃ N) ⊕ (M ≃ N)

/-- The actual distinguished pole chart used for an equation family. -/
def markedDeltaEquationSide_chart {M N : Type} (m : M) :
    MarkedDeltaEquationSide M N → MarkedDeltaLowIndex N
  | .inl _ => .inl ()
  | .inr τ => .inr (τ m)

/-- The forward and inverse coordinates attached to each matching. -/
def markedDeltaEquationSide_variables {M N : Type} (m : M)
    (I : MarkedDeltaLowIndex N → Type) : MarkedDeltaEquationSide M N → Type
  | .inl τ => MarkedIsomVariable (I (.inl ())) (I (.inr (τ m)))
  | .inr τ => MarkedIsomVariable (I (.inl ())) (I (.inr (τ m)))

/-- The presentation and inverse equations indexed for each side. -/
def markedDeltaEquationSide_indices {R M N : Type} [CommRing R] (m : M)
    (I : MarkedDeltaLowIndex N → Type) (r : ∀ i, Finset (MvPolynomial (I i) R)) :
    MarkedDeltaEquationSide M N → Type
  | .inl τ => {f // f ∈ r (.inr (τ m))} ⊕ I (.inl ())
  | .inr τ => {f // f ∈ r (.inl ())} ⊕ I (.inr (τ m))

/-- The literal presentation and inverse polynomials in the two charts. -/
def markedDeltaEquationSide_polynomials {R M N : Type} [CommRing R] (m : M)
    (I A : MarkedDeltaLowIndex N → Type) [∀ i, Fintype (I i)]
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    (a : ∀ i, I i → A i) (r : ∀ i, Finset (MvPolynomial (I i) R)) :
    ∀ j, markedDeltaEquationSide_indices m I r j →
      MvPolynomial (markedDeltaEquationSide_variables m I j) (A (markedDeltaEquationSide_chart m j))
  | .inl τ => markedIsomFirstAlgebraEquation (a (.inl ())) (r (.inr (τ m)))
  | .inr τ => markedIsomSecondAlgebraEquation (a (.inr (τ m))) (r (.inl ()))

/-- Literal normalized higher functions remain independent on the low
chart after transport along its actual scalar chart algebra equivalence. -/
theorem linearIndependent_markedDeltaTransportedHigherBasis
    {L A C : Type} [Field L] [CommRing A] [Algebra L A]
    {X : Scheme} [IsIntegral X] (c : X ⟶ Spec (.of L)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] (s : Spec (.of L) ⟶ X) (hs : s ≫ c = 𝟙 _)
    (m : ℕ) (hm : m ≠ 0) (H : X.IdealSheafData) (hH : H = s.ker ^ m)
    (hInv : H.IsInvertible) [Nonempty H.supportComplement] :
    let _ : Module L Γ(H.invModule, ⊤) := moduleSectionsOfHom c H.invModule ⊤
    let _ : Algebra L Γ(X, H.supportComplement) := algebraOfHom c H.supportComplement
    ∀ (basis : Module.Basis C L Γ(H.invModule, ⊤))
      (e : Γ(X, H.supportComplement) ≃ₐ[L] A),
      LinearIndependent L (fun j => e (markedPoleSectionFunction H hInv (basis j))) := by
  intro sectionModule chartAlg basis e
  obtain ⟨_, _, _, hLI, _⟩ := markedPoleSectionBasis_affineChart c s hs m hm H hH hInv basis
  exact hLI.map' e.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)

/-- The literal normalized pole basis and retained section evaluations
provide the geometric chart data used in the common parameter family. -/
def markedDeltaGeometricChart_of_normalizedPoleChart
    {R L A I C M : Type} [CommRing R] [Field L] [IsAlgClosed L] [CharZero L]
    [CommRing A] [Algebra R L] [Algebra R A] [Fintype M]
    {X : Scheme} [IsIntegral X] (c : X ⟶ Spec (.of L)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] (s : M → (Spec (.of L) ⟶ X))
    (hs : ∀ j, s j ≫ c = 𝟙 _)
    (hDistinct : Function.Injective (fun j => s j (IsLocalRing.closedPoint L)))
    (m : M)
    (hHyper : let _ : Algebra L X.functionField := (baseToFunctionField c).toAlgebra
      2 < 2 * genusFF L X.functionField + Fintype.card M)
    (n : ℕ) (hn : 0 < n)
    (P : X.IdealSheafData) (hP : P = (s m).ker ^ n) (hInv : P.IsInvertible)
    [Nonempty P.supportComplement] (hAff : IsAffineOpen P.supportComplement)
    (hInside : ∀ j : {j : M // j ≠ m}, ⊤ ≤ (s j.val) ⁻¹ᵁ P.supportComplement)
    (a : I → A) (u : C → A) (r : Finset (MvPolynomial I R)) (p : {j : M // j ≠ m} → A →ₐ[R] R) :
    let U := P.supportComplement
    let _ : Algebra L X.functionField := (baseToFunctionField c).toAlgebra
    let _ : Algebra L Γ(X, U) := algebraOfHom c U
    let _ : Algebra R Γ(X, U) := ((algebraMap L Γ(X, U)).comp (algebraMap R L)).toAlgebra
    let _ : Module L Γ(P.invModule, ⊤) := moduleSectionsOfHom c P.invModule ⊤
    let eval (j : {j : M // j ≠ m}) : Γ(X, U) →ₐ[L] L :=
      @affineMarkedSectionEvaluation L _ X c (s j.val) (hs j.val) P.supportComplement (hInside j)
    ∀ (basis : Module.Basis I L Γ(P.invModule, ⊤)), 2 * genusFF L X.functionField ≤ n →
    ∀ (g : A →ₐ[R] Γ(X, U)),
      g ∘ a = (fun i => markedPoleSectionFunction P hInv (basis i)) →
      LinearIndependent L (g ∘ u) →
      Function.Surjective (aeval (g ∘ a) : MvPolynomial I L →ₐ[L] Γ(X, U)) →
      RingHom.ker (aeval (g ∘ a) : MvPolynomial I L →ₐ[L] Γ(X, U)).toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap R L) '' (↑r : Set (MvPolynomial I R))) →
      (∀ j z, eval j (g z) = algebraMap R L (p j z)) →
      MarkedDeltaGeometricChart R L A Γ(X, U) I C {j : M // j ≠ m} a u r p := by
  intro U algebraFF algebraL algebraR sectionsModule eval basis hLarge g hGen hHigh hSurj hKer hEval
  obtain ⟨hLow, hRigid⟩ := actualNormalizedMarkedChart_rigidity_of_hyperbolic
    c s hs hDistinct m hHyper n hn
    P hP hInv hAff hInside hLarge basis
  have hLow' : LinearIndependent L (g ∘ a) := hGen.symm ▸ hLow
  refine ⟨g, eval, hSurj, hKer, hEval, hLow', hHigh, ?_⟩
  intro δ hBound hVanishing
  apply hRigid δ _ hVanishing
  intro i
  have hi : δ ((g ∘ a) i) ∈ Submodule.span L (Set.range (g ∘ a)) := hBound i
  rwa [hGen] at hi

/-- The tensor scalar marking in the parameter equations is precisely the
original section evaluated on the actual affine base-changed chart. -/
theorem markedDeltaCoefficientMark_eq_actual
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme} (c : X ⟶ Spec (.of R)) (d : Y ⟶ Spec (.of S))
    (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _)
    (τ : Spec (.of S) ⟶ Y) (hτ : τ ≫ d = 𝟙 _)
    (φ : Y ⟶ X) (hSquare : τ ≫ φ = Spec.algebraMap R S ≫ σ)
    (U : X.Opens) (V : Y.Opens) (hV : V ≤ φ ⁻¹ᵁ U)
    (hσU : ⊤ ≤ σ ⁻¹ᵁ U) (hτV : ⊤ ≤ τ ⁻¹ᵁ V) :
    let _ : Algebra R Γ(X, U) := algebraOfHom c U
    let _ : Algebra S Γ(Y, V) := algebraOfHom d V
    ∀ (e : S ⊗[R] Γ(X, U) ≃ₐ[S] Γ(Y, V)),
      (∀ z, e ((1 : S) ⊗ₜ[R] z) = φ.appLE U V hV z) →
      (affineMarkedSectionEvaluation d τ hτ V hτV).comp e.toAlgHom =
        markedDeltaCoefficientMark (affineMarkedSectionEvaluation c σ hσ U hσU) := by
  intro algebraR algebraS e he
  apply Algebra.TensorProduct.ext_ring
  apply AlgHom.ext
  intro z
  change affineMarkedSectionEvaluation d τ hτ V hτV (e ((1 : S) ⊗ₜ[R] z)) =
    markedDeltaCoefficientMark (affineMarkedSectionEvaluation c σ hσ U hσU) ((1 : S) ⊗ₜ[R] z)
  rw [he, markedDeltaCoefficientMark, AlgHom.liftEquiv_tmul, one_smul]
  exact affineMarkedSectionEvaluation_baseChange c d σ hσ τ hτ φ hSquare U V hV hσU hτV z

/-- The coefficient chart in a literal parameter system maps to every
later actual affine chart. Generation, the mapped relations, and retained
section evaluations are preserved under this change of the source ring. -/
theorem exists_markedDeltaScalarChartData
    {R S Q A B I M : Type} [CommRing R] [CommRing S] [CommRing Q] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R Q] [Algebra S Q] [IsScalarTower R S Q]
    [Algebra R A] [Algebra R B] [Algebra S B] [Algebra Q B]
    [IsScalarTower R S B] [IsScalarTower S Q B]
    (a : I → A) (r : Finset (MvPolynomial I R)) (g : A →ₐ[R] B)
    (p : M → A →ₐ[R] R) (pQ : M → B →ₐ[Q] Q)
    (hSurj : Function.Surjective (aeval (g ∘ a) : MvPolynomial I Q →ₐ[Q] B))
    (hKer : RingHom.ker (aeval (g ∘ a) : MvPolynomial I Q →ₐ[Q] B).toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R Q) '' (↑r : Set (MvPolynomial I R))))
    (hMark : ∀ m z, pQ m (g z) = algebraMap R Q (p m z)) :
    ∃ g' : S ⊗[R] A →ₐ[S] B,
      (∀ z, g' (markedDeltaCoefficientInclusion z) = g z) ∧
      Function.Surjective
        (aeval (g' ∘ markedDeltaCoefficientInclusion ∘ a) : MvPolynomial I Q →ₐ[Q] B) ∧
      RingHom.ker (aeval (g' ∘ markedDeltaCoefficientInclusion ∘ a) :
        MvPolynomial I Q →ₐ[Q] B).toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap S Q) ''
          (↑(markedDeltaCoefficientRelations (S := S) r) : Set (MvPolynomial I S))) ∧
      ∀ m z, pQ m (g' z) = algebraMap S Q (markedDeltaCoefficientMark (p m) z) := by
  classical
  let g' := g.liftEquiv R S A B
  let inc : A →ₐ[R] S ⊗[R] A := markedDeltaCoefficientInclusion
  have hg (z : A) : g' (inc z) = g z := by
    change g.liftEquiv R S A B ((1 : S) ⊗ₜ[R] z) = g z
    rw [AlgHom.liftEquiv_tmul, one_smul]
  have hGen : g' ∘ inc ∘ a = g ∘ a := funext fun i => hg (a i)
  refine ⟨g', hg, ?_, ?_, ?_⟩
  · change Function.Surjective (aeval (g' ∘ inc ∘ a) : MvPolynomial I Q →ₐ[Q] B)
    rwa [hGen]
  · change RingHom.ker (aeval (g' ∘ inc ∘ a) : MvPolynomial I Q →ₐ[Q] B).toRingHom = _
    rw [hGen, hKer, markedDeltaCoefficientRelations,
      @Finset.coe_image _ _ (Classical.decEq _), Set.image_image]
    congr 1
    apply Set.image_congr' rfl
    intro z
    rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq R S Q]
  · intro m z
    let left := ((pQ m).restrictScalars S).comp g'
    let right := (Algebra.ofId S Q).comp (markedDeltaCoefficientMark (p m))
    have h : left = right := by
      apply Algebra.TensorProduct.ext_ring
      apply AlgHom.ext
      intro w
      change pQ m (g' (inc w)) = algebraMap S Q (markedDeltaCoefficientMark (p m) (inc w))
      rw [hg, hMark, markedDeltaCoefficientMark]
      change _ = algebraMap S Q (((Algebra.ofId R S).comp (p m)).liftEquiv R S A S
        ((1 : S) ⊗ₜ[R] w))
      rw [AlgHom.liftEquiv_tmul, one_smul]
      exact IsScalarTower.algebraMap_apply R S Q (p m w)
    exact DFunLike.congr_fun h z

end AnabelianGeometry.WeightFiltration
