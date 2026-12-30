module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.SplitNormalizedCyclicCharacterTransport
public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicBaseLabels
public import Nyll.AnabelianGeometry.KummerTheory.CyclicRootAmbientField
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.OriginalCyclicBoundaryUnit

/-! # The original marked split comparison in its literal power coordinates -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace AlgebraicCurve AlgebraicCurve.RationalFunctionField
open AnabelianGeometry.ProjectiveLine AnabelianGeometry.WeightFiltration
open ProCGroups ProCGroups.ProC EtaleFundamentalGroups.Inertia
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

/-- Literal matched zero, infinity and one produce the genuine original
coordinate covers and their marked characters, with the same recovered
primary parameter and unit on every original boundary label. -/
theorem exists_splitCyclicMarkedOriginalCharacters
    (k κ Ω : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    [Field Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (τ : s ≃ t) (a b c : s) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : a.val = affinePoint 0) (hb : b.val = infinityPoint) (hc : c.val = affinePoint 1)
    (ha' : (τ a).val = affinePoint 0) (hb' : (τ b).val = infinityPoint)
    (hc' : (τ c).val = affinePoint 1) (p r : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity k (p ^ r)] :
    let n : ℕ+ := ⟨p ^ r, pow_pos (Fact.out : p.Prime).pos _⟩
    let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc κ)
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s n n.pos
    let : Algebra (originalFieldGeometricScheme k κ t).functionField Ω :=
      rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω t n n.pos
    let : IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationCyclicBaseAmbient_isAlgClosure k κ Ω s n n.pos
    let : IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω :=
      rationalConfigurationCyclicBaseAmbient_isAlgClosure k κ Ω t n n.pos
    ∀ (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω p ≃ₜ*
        rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω p)
      (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω p (Φ γ) =
        rationalConfigurationRetainedProjection k κ s Ω p γ),
    (∀ d : s, (rationalConfigurationPrimaryInertia k κ s Ω p
        (rationalConfigurationBoundaryPlace k κ s d)).map
          (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω Ω p Φ hΦ).toMonoidHom =
      rationalConfigurationPrimaryInertia k κ t Ω p
        (rationalConfigurationBoundaryPlace k κ t (τ d))) →
    ∃ (v₁ : Pic0.openKummerUnits k (RatFunc k)
        ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n)
      (v₂ : Pic0.openKummerUnits k (RatFunc k)
        ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen t).ι) n),
      (v₁.val : RatFunc k) = RatFunc.X ∧ (v₂.val : RatFunc k) = RatFunc.X ∧
    let W₁ := rationalConfigurationArithmeticCyclicCover k s n v₁
    let W₂ := rationalConfigurationArithmeticCyclicCover k t n v₂
    let y₁ := rationalConfigurationArithmeticBasePoint k κ s Ω
    let y₂ := rationalConfigurationArithmeticBasePoint k κ t Ω
    let π₁ := rationalConfigurationArithmeticProjection k κ s Ω
    let π₂ := rationalConfigurationArithmeticProjection k κ t Ω
    let A := rootsOfUnity (n : ℕ) κ
    let : TopologicalSpace A := ⊥
    ∃ (χ₁ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω p →ₜ* A)
      (χ₂ : rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω p →ₜ* A)
      (T₁ : Torsor A ((fiber y₁).obj W₁)) (T₂ : Torsor A ((fiber y₂).obj W₂))
      (w₁ : Pic0.openKummerUnits κ (RatFunc κ) ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s)) n)
      (w₂ : Pic0.openKummerUnits κ (RatFunc κ) ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ t)) n),
      (w₁.val : RatFunc κ) = RatFunc.X ∧ (w₂.val : RatFunc κ) = RatFunc.X ∧
      (∀ g, χ₁ (arithmeticProPMetabelianMk p π₁
        (rationalConfigurationGeometricInclusion k κ s Ω g)) =
        rationalConfigurationNamedKummerCharacter k κ s Ω n w₁ g) ∧
      (∀ g, χ₂ (arithmeticProPMetabelianMk p π₂
        (rationalConfigurationGeometricInclusion k κ t Ω g)) =
        rationalConfigurationNamedKummerCharacter k κ t Ω n w₂ g) ∧
      (∀ g z, g • z = T₁.toMulAction.toSMul.smul (χ₁ (arithmeticProPMetabelianMk p π₁ g)) z) ∧
      (∀ g z, g • z = T₂.toMulAction.toSMul.smul (χ₂ (arithmeticProPMetabelianMk p π₂ g)) z) ∧
      ∃ (e : Multiplicative ℤ_[p] ≃ₜ*
        ((primeToRootsSystem κ κ).inverseLimit ⧸
          proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit))
        (u : ℤ_[p]ˣ),
        (∀ d : s, RationalConfigurationBoundaryUnit k κ s t Ω Ω p Φ hΦ
          (rationalConfigurationBoundaryPlace k κ s d)
          (rationalConfigurationBoundaryPlace k κ t (τ d)) e u) ∧
        ∀ x, χ₂ (Φ x) = χ₁ x ^ ((u : ℤ_[p]).toZModPow r).val := by
  intro n closedΩ geom₁ geom₂ close₁ close₂ Φ hΦ hτ
  let : HasEnoughRootsOfUnity k (n : ℕ) := inferInstanceAs (HasEnoughRootsOfUnity k (p ^ r))
  obtain ⟨v₁, hv₁⟩ := exists_rationalConfiguration_normalizedCyclicUnit s a b ha hb n
  obtain ⟨v₂, hv₂⟩ := exists_rationalConfiguration_normalizedCyclicUnit t (τ a) (τ b) ha' hb' n
  let E₁ := rationalConfigurationBoundaryPlaceEquiv k κ s
  let E₂ := rationalConfigurationBoundaryPlaceEquiv k κ t
  let T := E₁.symm.trans (τ.trans E₂)
  have hT (d : s) : T (E₁ d) = E₂ (τ d) := by
    change E₂ (τ (E₁.symm (E₁ d))) = E₂ (τ d)
    rw [E₁.symm_apply_apply]
  have hMatch (v) : (rationalConfigurationPrimaryInertia k κ s Ω p v).map
      (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω Ω p Φ hΦ).toMonoidHom =
      rationalConfigurationPrimaryInertia k κ t Ω p (T v) := by
    obtain ⟨d, rfl⟩ := E₁.surjective v
    rw [hT]
    exact hτ d
  have hZero₁ : (E₁ a).val = placeOfPoint κ 0 := by
    change (rationalConfigurationBoundaryPlace k κ s a).val = _
    rw [rationalConfiguration_boundaryPlace_of_affineLabel k κ s a 0 ha, map_zero]
  have hZero₂ : (E₂ (τ a)).val = placeOfPoint κ 0 := by
    change (rationalConfigurationBoundaryPlace k κ t (τ a)).val = _
    rw [rationalConfiguration_boundaryPlace_of_affineLabel k κ t (τ a) 0 ha', map_zero]
  have hInf₁ := rationalConfiguration_boundaryPlace_of_infinityLabel k κ s b hb
  have hInf₂ := rationalConfiguration_boundaryPlace_of_infinityLabel k κ t (τ b) hb'
  obtain ⟨hc₁, hc₁'⟩ := cyclicLabel_rep_of_affinePoint c.val 1 hc
  obtain ⟨hc₂, hc₂'⟩ := cyclicLabel_rep_of_affinePoint (τ c).val 1 hc'
  obtain ⟨χ₁, χ₂, T₁, T₂, w₁, w₂, hw₁, hw₂, hχ₁, hχ₂, _, _, hact₁, hact₂, e, u, hμ, hχ⟩ :=
    splitNormalizedCyclicCharacter_transport k κ s t hs ht Ω Ω p r n rfl Φ hΦ T hMatch
      a b c hca hcb (τ a) (τ b) (τ c) (hT a) (hT b) (hT c)
      hZero₁ hInf₁ hZero₂ hInf₂ hc₁ hc₁' hc₂ hc₂' v₁ v₂ hv₁ hv₂
  refine ⟨v₁, v₂, hv₁, hv₂, χ₁, χ₂, T₁, T₂, w₁, w₂, hw₁, hw₂, hχ₁, hχ₂,
    hact₁, hact₂, e, u, ?_, hχ⟩
  intro d z
  have h := hμ (E₁ d) z
  have h₁ : E₁ d = rationalConfigurationBoundaryPlace k κ s d := rfl
  have h₂ : E₂ (τ d) = rationalConfigurationBoundaryPlace k κ t (τ d) := rfl
  rw [hT d, h₁, h₂] at h
  with_reducible exact h

end AnabelianGeometry.KummerTheory
