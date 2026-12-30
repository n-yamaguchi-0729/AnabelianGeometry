module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AffineFieldSource
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteGenericGaloisSurjectivity
public import Nyll.EtaleFundamentalGroups.Inertia.GenericLiftPointComparison
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootFiberTransitivity
public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.BareRationalArithmeticScalarRoots

/-! # Root coordinates of the original pointed covering-field quotient -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups.Inertia
open AnabelianGeometry.WeightFiltration

namespace EtaleFundamentalGroups

/-- An original pointed deck element scales a covering-field root by its
fiber character. An equivariant root coordinate and the image of the root
under the chosen fiber embedding differ by a root of unity fixed over the
base function field, so they give exactly the same scaling factor. -/
theorem pointedCoverQuotient_root_scale
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (W : FiniteEtale X) [IsGalois W]
    {Ω κ : Type} [Field Ω] [Field κ] [IsSepClosed Ω] [IsSepClosed κ]
    [Algebra X.functionField Ω] [IsSepClosure X.functionField Ω]
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : κ))
    (ι : κ →+* Ω) (a : rootsOfUnity (n : ℕ) κ → X.functionField)
    (ha : ∀ ζ, algebraMap X.functionField Ω (a ζ) = ι (ζ.val : κ))
    (w : (fiber (X.genericExtensionMorphism Ω)).obj W)
    (χ : π₁ᵉᵗ(X.genericExtensionMorphism Ω) → rootsOfUnity (n : ℕ) κ)
    (z : Ω) (hz : z ≠ 0)
    (hσ : ∀ σ : Gal(Ω/X.functionField),
      σ z = ι (χ (absoluteGenericGaloisToFundamentalGroup X Ω σ)).val * z) :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    ∀ r : W.left.functionField,
      (finiteEtaleFiberPointFunctionFieldAlgHom W w r) ^ (n : ℕ) = z ^ (n : ℕ) →
      ∀ γ, finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
        (X.genericExtensionMorphism Ω) W inferInstance w γ r =
          algebraMap X.functionField W.left.functionField (a (χ γ)) * r := by
  intro integral algebra r hpow γ
  obtain ⟨σ, rfl⟩ := absoluteGenericGaloisToFundamentalGroup_surjective X Ω γ
  let β := finiteEtaleFiberPointFunctionFieldAlgHom W w
  obtain ⟨ζ, hζ, _⟩ := Kummer.existsUnique_rootScale ι n hn z (β r) hz hpow.symm
  have hζfixed : σ (ι (ζ.val : κ)) = ι (ζ.val : κ) := by
    rw [← ha ζ, AlgEquiv.commutes]
  apply β.injective
  have hdeck := finiteEtaleGenericHomFunctionFieldAlgHom_absoluteGenericGalois_rebased
    Ω W inferInstance w σ
  dsimp only at hdeck
  rw [genericPointLiftRebase_absoluteGenericFiberIso] at hdeck
  have hdeck' : β (finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
      (X.genericExtensionMorphism Ω) W inferInstance w
      (absoluteGenericGaloisToFundamentalGroup X Ω σ) r) = σ (β r) := by
    rw [finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_apply]
    exact DFunLike.congr_fun hdeck r
  refine hdeck'.trans ?_
  calc
    σ (β r) = σ (ι (ζ.val : κ) * z) := congrArg σ hζ.symm
    _ = ι (ζ.val : κ) * σ z := by rw [map_mul, hζfixed]
    _ = ι ((χ (absoluteGenericGaloisToFundamentalGroup X Ω σ)).val : κ) * β r := by
      rw [hσ σ, mul_left_comm, hζ]
    _ = β (algebraMap X.functionField W.left.functionField
          (a (χ (absoluteGenericGaloisToFundamentalGroup X Ω σ))) * r) := by
      rw [map_mul, β.commutes, ha]

/-- The scaling formula uses the same torsor and the same root coordinate as
the original arithmetic-character computation. -/
theorem pointedCoverQuotient_root_scale_of_coordinate
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (W : FiniteEtale X) [IsGalois W]
    {Ω κ : Type} [Field Ω] [Field κ] [IsSepClosed Ω] [IsSepClosed κ]
    [Algebra X.functionField Ω] [IsSepClosure X.functionField Ω]
    (x : Spec (.of Ω) ⟶ X) (n : ℕ+) (hn : IsUnit ((n : ℕ) : κ))
    (ι : κ →+* Ω) (b : Ω) (hb : b ≠ 0)
    (a : rootsOfUnity (n : ℕ) κ → X.functionField)
    (ha : ∀ ζ, algebraMap X.functionField Ω (a ζ) = ι (ζ.val : κ))
    (t : Torsor (rootsOfUnity (n : ℕ) κ) ((fiber x).obj W))
    (χ : π₁ᵉᵗ(x) → rootsOfUnity (n : ℕ) κ)
    (hact : ∀ γ y, γ • y = t.toMulAction.toSMul.smul (χ γ) y)
    (hcoord : ArithmeticFiberRootCoordinate κ X Ω (n : ℕ) W x b ι t) :
    ∃ hx : x = X.genericExtensionMorphism Ω,
      let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
      let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
      ∀ (w : (fiber (X.genericExtensionMorphism Ω)).obj W) (r : W.left.functionField),
        (finiteEtaleFiberPointFunctionFieldAlgHom W w r) ^ (n : ℕ) = b →
        ∀ γ, finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
          (X.genericExtensionMorphism Ω) W inferInstance w γ r =
            algebraMap X.functionField W.left.functionField (a (χ (hx.symm ▸ γ))) * r := by
  obtain ⟨hx, eCan, hCan, eBare, hscale, hcompat⟩ := hcoord
  subst x
  refine ⟨rfl, ?_⟩
  intro integral algebra w r hr γ
  let z := (eBare w).val
  have hz : z ≠ 0 := by
    intro hz
    have hp := (eBare w).property
    change z ^ (n : ℕ) = b at hp
    rw [hz, zero_pow n.ne_zero] at hp
    exact hb hp.symm
  have hv (y : (fiber (X.genericExtensionMorphism Ω)).obj W) : eBare y = eCan y := by
    simpa only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, FintypeCat.id_apply] using hcompat y
  have hσ (σ : Gal(Ω/X.functionField)) :
      σ z = ι ((χ (absoluteGenericGaloisToFundamentalGroup X Ω σ)).val : κ) * z := by
    let g := absoluteGenericGaloisToFundamentalGroup X Ω σ
    have hg : g = fundamentalGroupHom (X.fromSpecStalk (genericPoint X))
        (ξ X.functionField Ω) (toAut (fib X.functionField Ω) Gal(Ω/X.functionField) σ) := by
      change absoluteGenericGaloisToFundamentalGroup X Ω σ = _
      rw [absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom]
      exact fieldSourceAbsoluteGaloisHom_apply_toAut (X.fromSpecStalk (genericPoint X)) σ
    have hCan' : (eCan (g • w)).val = σ (eCan w).val := by
      rw [hg]
      exact hCan σ w
    calc
      σ z = σ (eCan w).val := congrArg (fun v => σ v.val) (hv w)
      _ = (eCan (g • w)).val := hCan'.symm
      _ = (eBare (g • w)).val := congrArg Subtype.val (hv (g • w)).symm
      _ = ι ((χ g).val : κ) * z := by rw [hact g w, hscale]
  have h := pointedCoverQuotient_root_scale W n hn ι a ha w χ z hz hσ r
    (hr.trans (eBare w).property.symm) γ
  change _ = algebraMap X.functionField W.left.functionField (a (χ γ)) * r
  exact h

end EtaleFundamentalGroups
