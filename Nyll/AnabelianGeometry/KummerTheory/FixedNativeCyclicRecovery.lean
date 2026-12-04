module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.NativeCyclicChartMarking
public import Nyll.AnabelianGeometry.KummerTheory.NativeCyclicKummerRecovery

/-! # Recovery from the fixed original cyclic cover and its native chart data -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace AlgebraicCurve
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.ProjectiveLine
open AnabelianGeometry.WeightFiltration EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- The fixed native cyclic labels, their deck equation, and their actual
projective matching. The finite labels retain the original base cusp powers. -/
structure FixedNativeCyclicLabels
    (k L : Type) [Field k] [Field L] [Algebra k L]
    (s t : Finset (Projectivization k (k × k))) (τ : s ≃ t) (a b c : s)
    (p n : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ)
    (S T : Finset (Projectivization L (L × L))) (E₁ E₂ : Finset L) where
  /-- The bijection of the original finite affine coordinates. -/
  matching : E₁ ≃ E₂
  /-- Every root in the deck orbit of the reference cusp is present. -/
  roots : ∀ z : L, z ^ (p ^ n) = 1 → z ∈ E₁
  /-- The original target coordinate above the reference cusp is a deck root. -/
  reference : (matching ⟨1, roots 1 (one_pow _)⟩).val ^ (p ^ n) = 1
  /-- The common multiplier acts on the deck orbit of that reference coordinate. -/
  deck : ∀ z : E₁, z.val ^ (p ^ n) = 1 → (matching z).val =
    z.val ^ (PadicInt.toZModPow n (u : ℤ_[p])).val * (matching ⟨1, roots 1 (one_pow _)⟩).val
  /-- Each original finite base cusp is reached by the matched points of the two covers. -/
  cover : ∀ d : s, d ≠ b → ∃ x : E₁,
    x.val ^ (p ^ n) = algebraMap k L (crossRatio a.val b.val c.val d.val) ∧
    (matching x).val ^ (p ^ n) = algebraMap k L
      (crossRatio (τ a).val (τ b).val (τ c).val (τ d).val)
  /-- The native finite and infinite labels belong to the literal rational charts. -/
  projective : CyclicRecoveryProjectiveLabels S T matching

/-- Three distinct deck roots give three actual cusps on each literal cover
chart. No hyperbolicity bound for either chart is a separate input. -/
theorem FixedNativeCyclicLabels.card_ge_three
    {k L : Type} [Field k] [Field L] [Algebra k L]
    {s t : Finset (Projectivization k (k × k))} {τ : s ≃ t} {a b c : s}
    {p n : ℕ} [Fact p.Prime] {u : ℤ_[p]ˣ}
    {S T : Finset (Projectivization L (L × L))} {E₁ E₂ : Finset L}
    [HasEnoughRootsOfUnity L (p ^ n)]
    (labels : FixedNativeCyclicLabels k L s t τ a b c p n u S T E₁ E₂)
    (hm : 2 < p ^ n) : 3 ≤ S.card ∧ 3 ≤ T.card := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (p ^ n)
  let r : Fin 3 → E₁ := fun i => ⟨ζ ^ i.val, labels.roots _ (by
    rw [pow_right_comm, hζ.pow_eq_one, one_pow])⟩
  have hr : Function.Injective r := by
    intro i j h
    apply Fin.ext
    exact hζ.pow_inj (lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt hm))
      (lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hm)) (congrArg Subtype.val h)
  have hp : Function.Injective labels.projective.finiteLabel := by
    intro x y h
    apply Subtype.ext
    apply affinePoint_injective
    exact (labels.projective.sourceAffine x).symm.trans
      ((congrArg Subtype.val h).trans (labels.projective.sourceAffine y))
  have hS : 3 ≤ S.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective _ (hp.comp hr)
  have hST : S.card = T.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr labels.projective.matching
  exact ⟨hS, hST ▸ hS⟩

local instance compactFixedNativeCyclicKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

universe u₁ u₂

/-- The fixed native cover comparison, its actual chart intersections, and
its original deck labels recover one projective map carrying every original
cusp. The multiplier recovered from the original inertia is one. -/
theorem rationalConfiguration_schemeIso_of_fixed_nativeCyclicComparison
    (k L κ : Type) [Field k] [Infinite k] [Field L] [CharZero L] [Algebra k L]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra L κ] [IsAlgClosure L κ]
    (s t : Finset (Projectivization k (k × k))) (τ : s ≃ t)
    (a b c : s) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hm : 2 < p ^ n)
    (hfg : Field.FG L) [HasEnoughRootsOfUnity L (p ^ n)] (u : ℤ_[p]ˣ)
    (S T : Finset (Projectivization L (L × L))) (E₁ E₂ : Finset L)
    (labels : FixedNativeCyclicLabels k L s t τ a b c p n u S T E₁ E₂)
    (Ω : Type) [Field Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (e : Multiplicative ℤ_[p] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit))
    {P V : Type u₁} {Q W : Type u₂}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [CompactSpace W] [T2Space W]
    (π₁ : P →ₜ* Gal(κ/L)) (π₂ : Q →ₜ* Gal(κ/L))
    (Φ : ArithmeticProPMetabelianQuotient p π₁ ≃ₜ* ArithmeticProPMetabelianQuotient p π₂)
    (qV : V →ₜ* Gal(κ/L)) (qW : W →ₜ* Gal(κ/L))
    (i₁ : V →* P) (i₂ : W →* Q)
    (comparison : CyclicCoverFirstComparison p π₁ π₂ Φ qV qW i₁ i₂) :
    let : Field.FG L := hfg
    let : Algebra (originalFieldGeometricScheme L κ S).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra L κ S Ω
    let : Algebra (originalFieldGeometricScheme L κ T).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra L κ T Ω
    let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc κ)
    let : IsAlgClosure (originalFieldGeometricScheme L κ S).functionField Ω :=
      rationalConfigurationSharedAmbient_isAlgClosure L κ S Ω
    let : IsAlgClosure (originalFieldGeometricScheme L κ T).functionField Ω :=
      rationalConfigurationSharedAmbient_isAlgClosure L κ T Ω
    let τY := labels.projective.matching
    let εS := rationalConfigurationBoundaryPlaceEquiv L κ S
    let εT := rationalConfigurationBoundaryPlaceEquiv L κ T
    let τB := εS.symm.trans (τY.trans εT)
    ∀ (f : OverQuotientEquiv
        (arithmeticFirstProjection (arithmeticProPProjection p qV)).toMonoidHom
        (rationalConfigurationArithmeticProPAbelianProjection L κ S Ω p).toMonoidHom)
      (g : OverQuotientEquiv
        (arithmeticFirstProjection (arithmeticProPProjection p qW)).toMonoidHom
        (rationalConfigurationArithmeticProPAbelianProjection L κ T Ω p).toMonoidHom),
      NativeCyclicChartPeripheralData L κ S T τY τB Ω Ω p π₁ π₂ Φ qV qW i₁ i₂ f g e (u : ℤ_[p]) →
      let M := matchTriplesLinearEquiv a.val b.val c.val (τ a).val (τ b).val (τ c).val
        (Subtype.val_injective.ne hab) (Subtype.val_injective.ne hcb)
        (Subtype.val_injective.ne hca) (Subtype.val_injective.ne (τ.injective.ne hab))
        (Subtype.val_injective.ne (τ.injective.ne hcb))
        (Subtype.val_injective.ne (τ.injective.ne hca))
      u = 1 ∧ (∀ d : s, projectiveLinearEquiv M d.val = (τ d).val) ∧
        ∃ I : (rationalConfigurationOpen s : Scheme) ≅ (rationalConfigurationOpen t : Scheme),
          I.hom ≫ (rationalConfigurationOpen t).ι =
            (rationalConfigurationOpen s).ι ≫ (pairLinearCoordinateIso M).hom ∧
          I.hom ≫ ((rationalConfigurationOpen t).ι ≫ π k 1) =
            (rationalConfigurationOpen s).ι ≫ π k 1 := by
  intro fgL amb₁ amb₂ closedΩ clo₁ clo₂ τY εS εT τB f g peripheral M
  obtain ⟨β, hβ, marking⟩ := exists_cyclicFirstBoundaryMarking_of_nativeComparison
    L κ S T τY τB Ω Ω p π₁ π₂ Φ qV qW i₁ i₂ f g e (u : ℤ_[p]) comparison peripheral
  exact rationalConfiguration_schemeIso_of_nativeCyclicKummer k L κ s t τ a b c
    hab hca hcb p n hm hfg E₁ E₂ labels.roots labels.matching u labels.reference labels.deck
    labels.cover S T labels.projective Ω e β hβ marking

end AnabelianGeometry.KummerTheory
