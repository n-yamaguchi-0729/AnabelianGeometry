/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.CoverCoefficientSourceLift
public import Nyll.AnabelianGeometry.WeightFiltration.AlignedBoundaryGeometricGaloisAction
public import Nyll.AnabelianGeometry.CuspidalInertia.ArithmeticMetabelianCuspAction

/-! # Coefficient conjugation on the original retained arithmetic group -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC KummerTheory

namespace AnabelianGeometry.WeightFiltration

/-- The lifted coefficient automorphism has its original Galois label
and induces the same conjugation on the retained absolute geometric group. -/
theorem exists_metabelian_baseCoefficientSource
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k)) (Ω : Type) [Field Ω] [IsSepClosed Ω]
    [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
    [IsIntegral (pullback (Spec.algebraMap k κ) f : Scheme)]
    [Algebra (pullback (Spec.algebraMap k κ) f : Scheme).functionField Ω]
    [IsSepClosure (pullback (Spec.algebraMap k κ) f : Scheme).functionField Ω]
    (p : ℕ) [Fact p.Prime] :
    let α := Spec.algebraMap k κ
    let Y := (pullback α f : Scheme)
    let u := pullback.snd α f
    let y := Y.genericExtensionMorphism Ω
    let x := y ≫ u
    let F := Y.functionField
    let q := arithmeticFundamentalGroupHom k κ f x
    let r := arithmeticProPMetabelianProjection p q
    let β := arithmeticProPMetabelianMk p q
    let j := (fundamentalGroupHom u y).toMonoidHom.comp
      (absoluteGenericGaloisToFundamentalGroup Y Ω)
    let m := β.toMonoidHom.comp j
    ∀ (_hy : y ≫ pullback.fst α f = ξ κ Ω)
      (hx : x ≫ f = ξ k Ω)
      (_hAlign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hx)).symm =
        ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm)
      (σ : Gal(κ/k)),
    let θ := (coefficientBaseChangeIso k κ f σ).hom.functionFieldRingEquivOfIsOpenImmersion
    ∃ (a : Ω ≃+* Ω) (ha : ∀ z : F, a (algebraMap F Ω z) = algebraMap F Ω (θ z))
      (b : ArithmeticProPMetabelianQuotient p q),
      r b = σ ∧ ∀ ρ : Gal(Ω/F), m (semilinearGaloisConjugateEquiv θ a ha ρ) =
        b * m ρ * b⁻¹ := by
  intro α Y u y x F q r β j m hy hx hAlign σ θ
  obtain ⟨a, ha, hpt, hlabel⟩ := genericCoefficient_sourceAction_of_alignedComparison
    k κ X f Ω y rfl hy hx hAlign σ
  let e := Scheme.Spec.mapIso a.toCommRingCatIso.op
  have hsource : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ x = x := by
    change Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (y ≫ u) = y ≫ u
    rw [← Category.assoc, hpt, Category.assoc, coefficientBaseChangeIso_hom_snd]
  let γ := Aut.of (fiberSourceIso x e ≪≫ eqToIso (congrArg fiber hsource))
  let b := β γ
  have hb : r b = σ := (arithmeticProPMetabelianProjection_mk p q γ).trans hlabel
  refine ⟨a, ha, b, hb, fun ρ => ?_⟩
  have h : j (semilinearGaloisConjugateEquiv θ a ha ρ) = γ * j ρ * γ⁻¹ :=
    absoluteGenericGalois_source_conjugation u θ a ha hsource ρ
  have hm : β (γ * j ρ * γ⁻¹) = b * m ρ * b⁻¹ := by
    change β (γ * j ρ * γ⁻¹) = β γ * β (j ρ) * (β γ)⁻¹
    simp only [map_mul, map_inv]
  exact (congrArg β h).trans hm

end AnabelianGeometry.WeightFiltration
