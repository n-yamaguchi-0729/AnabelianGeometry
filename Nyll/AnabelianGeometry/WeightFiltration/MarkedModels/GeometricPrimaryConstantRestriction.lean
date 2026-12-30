module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.GeometricPrimaryFunctoriality
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryCompactificationSquare
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ConstantFieldTower
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldComparisonConjugator

/-! # Geometric primary action under an actual finite constant base change -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ProCGroups ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma
open EtaleFundamentalGroups

namespace AlgebraicGeometry.FiniteEtale

universe u

private theorem fieldExtensionComparisonConjugator_pointed
    (k E κ : Type u) [Field k] [Field E] [Field κ]
    [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
    [IsSepClosure k κ] [IsSepClosure E κ] [IsSepClosed κ]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (c : Y ⟶ Spec (.of E))
    (a : Y ⟶ X) (ha : a ≫ f = c ≫ Spec.algebraMap k E)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Y) (x : Spec (.of Ω) ⟶ X) (hx : z ≫ a = x)
    (g : π₁ᵉᵗ(z)) :
    (arithmeticFundamentalGroupHom E κ c z g).restrictScalars k =
      fieldExtensionComparisonConjugator k E κ (z ≫ c) *
        arithmeticFundamentalGroupHom k κ f x (pointedFundamentalGroupHom a z x hx g) *
        (fieldExtensionComparisonConjugator k E κ (z ≫ c))⁻¹ := by
  subst x
  exact fieldExtensionComparisonConjugator_arithmetic k E κ f c a ha z g

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] (E : IntermediateField k κ)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {Ω : Type u} [Field Ω]
    (yE : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom E.val.toRingHom))
      (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f))

local notation "φ" => Spec.map (CommRingCat.ofHom (algebraMap k E))
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k κ))
local notation "ψ" => Spec.map (CommRingCat.ofHom E.val.toRingHom)
local notation "fE" => Limits.pullback.fst φ f
local notation "T" => constantFieldTowerIso k κ E X f
local notation "t" => Iso.hom T
local notation "y" => yE ≫ t
local notation "zE" => yE ≫ Limits.pullback.snd ψ fE
local notation "z" => y ≫ Limits.pullback.snd b f

/-- The actual coefficient tower isomorphism induces the corresponding
isomorphism of the two actual geometric fundamental groups. -/
def constantGeometricGroupEquiv : π₁ᵉᵗ(yE) ≃ₜ* π₁ᵉᵗ(y) :=
  pointedFundamentalGroupEquivOfIso T yE y rfl

/-- The comparison above is the original map on actual representatives. -/
theorem constantGeometricGroupEquiv_apply (g : π₁ᵉᵗ(yE)) :
    constantGeometricGroupEquiv k κ E f yE g = fundamentalGroupHom t yE g :=
  pointedFundamentalGroupEquivOfIso_apply T yE y rfl g

variable [IsSepClosure k κ] [IsSepClosed κ] [IsSepClosure E κ] [IsSepClosed Ω]
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f : Scheme)]
    [QuasiSeparatedSpace
      (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f : Scheme)]
    [ConnectedSpace (Limits.pullback (Spec.algebraMap k κ) f : Scheme)]
    [ConnectedSpace (Limits.pullback (Spec.algebraMap E κ)
      (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) : Scheme)]

/-- The geometric primary map over the actual finite constant extension
intertwines the Galois action through the computed arithmetic conjugator. -/
theorem constantGeometricPrimaryEquiv_action
    (p : ℕ) [Fact p.Prime] (s : Gal(κ/E)) (v : AbelianProPQuotient p (π₁ᵉᵗ(yE))) :
    let d := fieldExtensionComparisonConjugator k E κ (zE ≫ fE)
    let A := TwoPrimeSet.primaryCongr p (constantGeometricGroupEquiv k κ E f yE)
    A (geometricPrimaryGaloisAut E κ fE yE p s v) = geometricPrimaryGaloisAut k κ f y p
      (d⁻¹ * s.restrictScalars k * d) (A v) := by
  intro d A
  let πE := arithmeticFundamentalGroupHom E κ fE zE
  let π := arithmeticFundamentalGroupHom k κ f z
  let pE := Limits.pullback.snd ψ fE
  let pκ := Limits.pullback.snd b f
  let q := Limits.pullback.snd φ f
  have ht : t ≫ pκ = pE ≫ q := constantFieldTowerIso_hom_snd k κ E X f
  have hz : zE ≫ q = z := by
    calc
      (yE ≫ pE) ≫ q = yE ≫ (pE ≫ q) := Category.assoc _ _ _
      _ = yE ≫ (t ≫ pκ) := congrArg (yE ≫ ·) ht.symm
      _ = (yE ≫ t) ≫ pκ := (Category.assoc _ _ _).symm
  let F := pointedFundamentalGroupHom q zE z hz
  let G := fundamentalGroupHom t yE
  have hcomp (g : π₁ᵉᵗ(yE)) :
      fundamentalGroupHom pκ y (G g) = F (fundamentalGroupHom pE yE g) := by
    have h : (pointedFundamentalGroupHom pκ y z rfl).comp
        (pointedFundamentalGroupHom t yE y rfl) =
          F.comp (pointedFundamentalGroupHom pE yE zE rfl) := by
      have h₁ := pointedFundamentalGroupHom_comp t pκ yE y z rfl rfl
      have h₂ := pointedFundamentalGroupHom_comp pE q yE zE z rfl hz
      exact h₁.trans ((pointedFundamentalGroupHom_eq_of_morphism_eq ht yE z _ _).trans h₂.symm)
    exact DFunLike.congr_fun h g
  have hq : q ≫ f = fE ≫ φ := Limits.pullback.condition.symm
  have hlabel (g : π₁ᵉᵗ(zE)) : π (F g) = d⁻¹ * (πE g).restrictScalars k * d := by
    have hl := fieldExtensionComparisonConjugator_pointed k E κ f fE q hq zE z hz g
    change (πE g).restrictScalars k = d * π (F g) * d⁻¹ at hl
    rw [hl]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  have hm (a : AbelianProPQuotient p (π₁ᵉᵗ(yE))) : A a = AbelianProPQuotient.map p G a := rfl
  have hnat := geometricPrimaryGaloisAut_natural_of_labels E k κ fE f yE y F G hcomp
    (fun s => d⁻¹ * s.restrictScalars k * d) hlabel p s v
  exact (hm _).trans (hnat.trans
    (congrArg (geometricPrimaryGaloisAut k κ f y p (d⁻¹ * s.restrictScalars k * d)) (hm v).symm))

/-- Correcting the actual coefficient tower map by the computed Galois
conjugator intertwines the original actions with the literal label restriction. -/
theorem constantGeometricPrimaryEquiv_action_strict
    (p : ℕ) [Fact p.Prime] (s : Gal(κ/E)) (v : AbelianProPQuotient p (π₁ᵉᵗ(yE))) :
    let d := fieldExtensionComparisonConjugator k E κ (zE ≫ fE)
    let A := TwoPrimeSet.primaryCongr p (constantGeometricGroupEquiv k κ E f yE)
    let B := A.trans (geometricPrimaryGaloisAut k κ f y p d)
    B (geometricPrimaryGaloisAut E κ fE yE p s v) =
      geometricPrimaryGaloisAut k κ f y p (s.restrictScalars k) (B v) := by
  intro d A B
  let ρ := geometricPrimaryGaloisAut k κ f y p
  let σ := s.restrictScalars k
  have h := constantGeometricPrimaryEquiv_action k κ E f yE p s v
  have hg : d * (d⁻¹ * σ * d) = σ * d := by
    simp only [← mul_assoc, mul_inv_cancel, one_mul]
  calc
    ρ d (A (geometricPrimaryGaloisAut E κ fE yE p s v)) =
        ρ d (ρ (d⁻¹ * σ * d) (A v)) := congrArg (ρ d) h
    _ = ρ (d * (d⁻¹ * σ * d)) (A v) :=
      (geometricPrimaryGaloisAut_mul k κ f y p d (d⁻¹ * σ * d) (A v)).symm
    _ = ρ (σ * d) (A v) := congrArg (fun γ => ρ γ (A v)) hg
    _ = ρ σ (ρ d (A v)) := geometricPrimaryGaloisAut_mul k κ f y p σ d (A v)

end AlgebraicGeometry.FiniteEtale
