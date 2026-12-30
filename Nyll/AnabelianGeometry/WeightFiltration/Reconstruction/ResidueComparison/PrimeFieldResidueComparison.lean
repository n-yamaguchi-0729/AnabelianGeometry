/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.HyperbolicTameMixedAtPoints
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.ResidueAbelianComparison
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction

/-! # Finite-field curve reconstruction and geometric comparison modulo powers -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.FiniteField
open AnabelianGeometry.WeightFiltration
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u v

section

variable {P Q G H : Type u} {Γ : Type v}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [CompactSpace P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] [CompactSpace Q]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (ρ : Q →ₜ* Γ) [CompactSpace π.ker] [CompactSpace ρ.ker]
  (sigma : Set ℕ) (e : G ≃ₜ* π.ker) (f : H ≃ₜ* ρ.ker)
  (R : ArithmeticQuotient sigma π.ker ≃ₜ* ArithmeticQuotient sigma ρ.ker)
  (hR : ∀ g, arithmeticProjection sigma ρ (R g) = arithmeticProjection sigma π g)

local notation "M[" T "]" => Quotient (G := T) sigma
local notation "Ab[" T "]" => TopologicalAbelianization T
local notation "a[" T "]" => TopologicalAbelianization.map (MixedAbelianProSigma.mk (G := T) sigma)

/-- Compute the first comparison from a source tame representative and any
representative of its full abelian image. -/
theorem residueFirstEquiv_of_geometricRepresentative
    (V : M[G] ≃ₜ* M[H]) (A : Ab[G] ≃ₜ* Ab[H])
    (hA : ∀ z, TopologicalAbelianization.congr V (a[G] z) = a[H] (A z)) :
    let j := (MixedAbelianProSigma.congr sigma e).trans (arithmeticGeometricKernelEquiv sigma π)
    let k := (MixedAbelianProSigma.congr sigma f).trans (arithmeticGeometricKernelEquiv sigma ρ)
    (∀ z, R (j z : ArithmeticQuotient sigma π.ker) = k (V z)) →
    ∀ (x : G) (s : P) (v : ρ.ker), (e x : P) = s →
      TopologicalAbelianization.mk ρ.ker v =
        TopologicalAbelianization.congr f (A (TopologicalAbelianization.mk G x)) →
      firstEquivOfMarked sigma π ρ R hR (arithmeticFirstMk π.ker s) =
        (arithmeticFirstGeometricMap ρ v : ArithmeticFirstQuotient ρ.ker) := by
  intro j k h x s v hx hv
  have h := residueFirstEquiv_on_specializedGeometricAbelianization π ρ sigma e f R hR V A hA
    h (TopologicalAbelianization.mk G x)
  rw [← hv, arithmeticFirstGeometricEquiv_apply_mk] at h
  change firstEquivOfMarked sigma π ρ R hR (arithmeticFirstMk π.ker (e x : P)) =
    (arithmeticFirstGeometricMap ρ v : ArithmeticFirstQuotient ρ.ker) at h
  exact (congrArg (fun z => firstEquivOfMarked sigma π ρ R hR (arithmeticFirstMk π.ker z))
    hx.symm).trans h

end

/-- Both three or more punctures and the twice-punctured elliptic
type satisfy the strict hyperbolicity inequality. -/
theorem hyperbolic_of_three_or_type_one_two (g r : ℕ)
    (h : 3 ≤ r ∨ (g, r) = (1, 2)) : 2 < 2 * g + r := by
  rcases h with h | h
  · exact lt_of_lt_of_le (show 2 < r from h) (Nat.le_add_left _ _)
  · have hg : g = 1 := congrArg Prod.fst h
    have hr : r = 2 := congrArg Prod.snd h
    rw [hg, hr]
    decide

/-- Every source with three or more punctures or of type (1,2)
lies outside the once-punctured elliptic exception. -/
theorem not_one_one_of_three_or_type_one_two (g r : ℕ)
    (h : 3 ≤ r ∨ (g, r) = (1, 2)) : (g, r) ≠ (1, 1) := by
  intro he
  have hr : r = 1 := congrArg Prod.snd he
  rcases h with h | h
  · omega
  · have : r = 2 := congrArg Prod.snd h
    omega

end AnabelianGeometry.WeightFiltration

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
  [IsLocallyNoetherian X₁] [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsLocallyNoetherian X₂] [CompactSpace X₂] [QuasiSeparatedSpace X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁] [GeometricallyConnected c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂] [GeometricallyConnected c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "B₁" => GeometricBoundaryPoint k κ c₁ j₁

local notation "B₂" => GeometricBoundaryPoint k κ c₂ j₂

local notation "β" => Spec.algebraMap k κ
local notation "f₁" => j₁ ≫ c₁
local notation "f₂" => j₂ ≫ c₂
local notation "a₁" => Limits.pullback.snd β f₁
local notation "a₂" => Limits.pullback.snd β f₂

variable {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (x : Spec (.of Ω₁) ⟶ Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))
  (y : Spec (.of Ω₂) ⟶ Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))

/-- Prime-field reconstruction at the chosen specialization points
realizes the specified full abelian comparison modulo the comparison modulus. -/
theorem exists_primeField_specializedAbelianIso_of_hyperbolic
    (p : ℕ) (hp : p.Prime) (hcard : Nat.card k = p)
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hHyper : 2 < 2 * SmoothProperCurve.geometricGenus k c₁ + Nat.card B₁)
    (hExc : (SmoothProperCurve.geometricGenus k c₁, Nat.card B₁) ≠ (1, 1))
    {G H : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    (d : π₁ᵉᵗ(x) →ₜ* G) (e : π₁ᵉᵗ(y) →ₜ* H) (N : ℕ) :
    let q₁ := tameProjection c₁ j₁ (x ≫ a₁)
    let q₂ := tameProjection c₂ j₂ (y ≫ a₂)
    let P₁ := tameArithmeticProjection k κ c₁ j₁ (x ≫ a₁)
    let P₂ := tameArithmeticProjection k κ c₂ j₂ (y ≫ a₂)
    ∀ (i₁ : G ≃ₜ* P₁.ker) (i₂ : H ≃ₜ* P₂.ker),
      (∀ w, (i₁ (d w) : π₁ᵗ(c₁, j₁, x ≫ a₁)) = q₁ (fundamentalGroupHom a₁ x w)) →
      (∀ w, (i₂ (e w) : π₁ᵗ(c₂, j₂, y ≫ a₂)) = q₂ (fundamentalGroupHom a₂ y w)) →
    ∀ (R : ArithmeticQuotient sigma P₁.ker ≃ₜ* ArithmeticQuotient sigma P₂.ker)
      (_hR : ∀ a, arithmeticProjection sigma P₂ (R a) = arithmeticProjection sigma P₁ a)
      (V : MixedAbelianProSigma.Quotient (G := G) sigma ≃ₜ*
        MixedAbelianProSigma.Quotient (G := H) sigma)
      (A : TopologicalAbelianization G ≃ₜ* TopologicalAbelianization H),
      (∀ z,
        TopologicalAbelianization.congr V
            (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) z) =
          TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (A z)) →
    let E₁ := (MixedAbelianProSigma.congr sigma i₁).trans (arithmeticGeometricKernelEquiv sigma P₁)
    let E₂ := (MixedAbelianProSigma.congr sigma i₂).trans (arithmeticGeometricKernelEquiv sigma P₂)
    (∀ z, R (E₁ z : ArithmeticQuotient sigma P₁.ker) = E₂ (V z)) →
    let q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization P₂.ker) N).range
    (∀ (g : π₁ᵗ(c₂, j₂, y ≫ a₂)) (z : TopologicalAbelianization P₂.ker),
      q (conjugationTopologicalAbelianizationContinuousAut P₂.ker g z) = q z) →
    ∃ (T : C₁ ≅ C₂) (F : X₁ ≅ X₂) (hf : F.hom ≫ f₂ = f₁),
      j₁ ≫ T.hom = F.hom ≫ j₂ ∧ T.hom ≫ c₂ = c₁ ∧
      let Fκ := coefficientBaseChangeSchemeIso β f₁ f₂ F hf
      ∀ (t : fiber (x ≫ Fκ.hom) ≅ fiber y)
        (a : TopologicalAbelianization (π₁ᵉᵗ(x))),
        q (TopologicalAbelianization.congr i₂
            (TopologicalAbelianization.map e (geometricAbelianMap x y Fκ.hom t a))) =
          q (TopologicalAbelianization.congr i₂ (A (TopologicalAbelianization.map d a))) := by
  intro q₁ q₂ P₁ P₂ i₁ i₂ hi₁ hi₂ R hR V A hA E₁ E₂ hE q hTriv
  have hReconstruction := exists_primeField_tameMixed_at_points_of_hyperbolic
    k κ c₁ c₂ j₁ j₂ (x ≫ a₁) (y ≫ a₂) p hp hcard sigma hprime hHyper hExc
  refine (hReconstruction R hR).elim fun T hT => ?_
  refine hT.elim fun F hF => ?_
  have hf := hF.2.2.1
  refine hF.2.2.2.elim fun s hs => ?_
  refine hs.elim fun b hIso => ?_
  refine ⟨T, F, hf, hF.1, hF.2.1, ?_⟩
  intro Fκ t a
  refine (TopologicalAbelianization.surjective_mk (π₁ᵉᵗ(x)) a).elim fun w hw => ?_
  rw [← hw]
  let u := TopologicalAbelianization.mk G (d w)
  let δ := (ContinuousMonoidHom.ofClass i₂).comp e
  refine (TopologicalAbelianization.surjective_mk P₂.ker
    (TopologicalAbelianization.congr i₂ (A u))).elim fun v hv => ?_
  have hRight := residueFirstEquiv_of_geometricRepresentative P₁ P₂ sigma i₁ i₂ R hR V A hA
    hE (d w) (q₁ (fundamentalGroupHom a₁ x w)) v (hi₁ w) hv
  have hIsoW := hIso (fundamentalGroupHom a₁ x w)
  have hConj := hIsoW.trans (congrArg (fun z => b.val⁻¹ * z * b.val) hRight)
  have hSquare := coefficientBaseChangeSchemeIso_snd β f₁ f₂ F hf
  have hCoefficientComparison := residueArithmeticFirst_modPower_eq_of_coefficientSquare
    a₁ a₂ Fκ.hom F.hom hSquare x y t s P₂ q₂ δ hi₂ N w v b.val⁻¹
  have hPath (a : π₁ᵉᵗ((x ≫ a₁) ≫ F.hom)) : continuousConjAut s a = s.conjAut a := rfl
  have hMod := hCoefficientComparison (by
    dsimp only [q₂, P₂]
    simpa only [ContinuousMonoidHom.coe_comp, Function.comp_apply, hPath, inv_inv]
      using hConj) hTriv
  change q (TopologicalAbelianization.mk P₂.ker
      (δ (t.conjAut (fundamentalGroupHom Fκ.hom x w)))) =
        q (TopologicalAbelianization.congr i₂ (A u))
  exact hMod.trans (congrArg q hv)

/-- The comparison for three or more punctures or type (1,2). -/
theorem exists_primeField_specializedAbelianIso_of_three_or_type_one_two
    (p : ℕ) (hp : p.Prime) (hcard : Nat.card k = p)
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁ ∨
      (SmoothProperCurve.geometricGenus k c₁, Nat.card B₁) = (1, 2))
    {G H : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    (d : π₁ᵉᵗ(x) →ₜ* G) (e : π₁ᵉᵗ(y) →ₜ* H) (N : ℕ) :
    type_of% (exists_primeField_specializedAbelianIso_of_hyperbolic
      k κ c₁ c₂ j₁ j₂ x y p hp hcard sigma hprime
      (hyperbolic_of_three_or_type_one_two _ _ hr)
      (not_one_one_of_three_or_type_one_two _ _ hr) d e N) :=
  exists_primeField_specializedAbelianIso_of_hyperbolic
    k κ c₁ c₂ j₁ j₂ x y p hp hcard sigma hprime
    (hyperbolic_of_three_or_type_one_two _ _ hr)
    (not_one_one_of_three_or_type_one_two _ _ hr) d e N

/-- Prime-field reconstruction at the chosen specialization points
realizes the specified full abelian comparison modulo the comparison modulus. -/
theorem exists_primeField_curveIso_realizing_specializedGeometricAbelianization
    (p : ℕ) (hp : p.Prime) (hcard : Nat.card k = p)
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁)
    {G H : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    (d : π₁ᵉᵗ(x) →ₜ* G) (e : π₁ᵉᵗ(y) →ₜ* H) (N : ℕ) :
    let q₁ := tameProjection c₁ j₁ (x ≫ a₁)
    let q₂ := tameProjection c₂ j₂ (y ≫ a₂)
    let P₁ := tameArithmeticProjection k κ c₁ j₁ (x ≫ a₁)
    let P₂ := tameArithmeticProjection k κ c₂ j₂ (y ≫ a₂)
    ∀ (i₁ : G ≃ₜ* P₁.ker) (i₂ : H ≃ₜ* P₂.ker),
      (∀ w, (i₁ (d w) : π₁ᵗ(c₁, j₁, x ≫ a₁)) = q₁ (fundamentalGroupHom a₁ x w)) →
      (∀ w, (i₂ (e w) : π₁ᵗ(c₂, j₂, y ≫ a₂)) = q₂ (fundamentalGroupHom a₂ y w)) →
    ∀ (R : ArithmeticQuotient sigma P₁.ker ≃ₜ* ArithmeticQuotient sigma P₂.ker)
      (_hR : ∀ a, arithmeticProjection sigma P₂ (R a) = arithmeticProjection sigma P₁ a)
      (V : MixedAbelianProSigma.Quotient (G := G) sigma ≃ₜ*
        MixedAbelianProSigma.Quotient (G := H) sigma)
      (A : TopologicalAbelianization G ≃ₜ* TopologicalAbelianization H),
      (∀ z,
        TopologicalAbelianization.congr V
            (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) z) =
          TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (A z)) →
    let E₁ := (MixedAbelianProSigma.congr sigma i₁).trans (arithmeticGeometricKernelEquiv sigma P₁)
    let E₂ := (MixedAbelianProSigma.congr sigma i₂).trans (arithmeticGeometricKernelEquiv sigma P₂)
    (∀ z, R (E₁ z : ArithmeticQuotient sigma P₁.ker) = E₂ (V z)) →
    let q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization P₂.ker) N).range
    (∀ (g : π₁ᵗ(c₂, j₂, y ≫ a₂)) (z : TopologicalAbelianization P₂.ker),
      q (conjugationTopologicalAbelianizationContinuousAut P₂.ker g z) = q z) →
    ∃ (T : C₁ ≅ C₂) (F : X₁ ≅ X₂) (hf : F.hom ≫ f₂ = f₁),
      j₁ ≫ T.hom = F.hom ≫ j₂ ∧ T.hom ≫ c₂ = c₁ ∧
      let Fκ := coefficientBaseChangeSchemeIso β f₁ f₂ F hf
      ∀ (t : fiber (x ≫ Fκ.hom) ≅ fiber y)
        (a : TopologicalAbelianization (π₁ᵉᵗ(x))),
        q (TopologicalAbelianization.congr i₂
            (TopologicalAbelianization.map e (geometricAbelianMap x y Fκ.hom t a))) =
          q (TopologicalAbelianization.congr i₂ (A (TopologicalAbelianization.map d a))) := by
  exact exists_primeField_specializedAbelianIso_of_three_or_type_one_two
    k κ c₁ c₂ j₁ j₂ x y p hp hcard sigma hprime (Or.inl hr) d e N

end EtaleFundamentalGroups.Tame
