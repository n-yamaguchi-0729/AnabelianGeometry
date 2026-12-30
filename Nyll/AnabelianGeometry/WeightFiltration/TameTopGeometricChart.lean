module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FiniteStageGeometricCover
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricCoverKernel
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.MarkedGeometricCoverDeck
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.PointedTameGeometricProjection

/-! # Actual pointed geometric Galois covers of the intrinsic top quotients -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups
open ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]

local notation "b" => Spec.algebraMap k E
local notation "ψ" => Spec.algebraMap E κ
local notation "φ" => Spec.algebraMap k κ
local notation "f" => j ≫ c
local notation "Xbar" => Limits.pullback φ f
local notation "aE" => Limits.pullback.snd b f
local notation "dE" => Limits.pullback.fst b f
local notation "a" => Limits.pullback.snd φ f

variable [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (j ≫ c))]
  [IsIntegral (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [IsNormalIntegral (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [IsLocallyNoetherian (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
  (sigma sigma' : Set ℕ)
  (U : OpenNormalSubgroup
    (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma' (tameArithmeticProjection k κ c j x)))
  (W : FiniteEtale (Limits.pullback (Spec.algebraMap k E) (j ≫ c)))
  [CompactSpace W.left] [QuasiSeparatedSpace W.left]
  [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap E κ)
      (W.hom ≫ Limits.pullback.fst (Spec.algebraMap k E) (j ≫ c)))]

local notation "π" => tameArithmeticProjection k κ c j x
local notation "N" => TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' π U
  (tameProjection c j x)

/-- The geometric model of the specified arithmetic top cover has the
original intrinsic top deck group, with the exact pointed monodromy. -/
theorem exists_topGeometricChart_of_pointedModel
    (y : Spec (.of Ω) ⟶ W.left) (hy : y ≫ W.hom ≫ aE = x)
    (e : π₁ᵉᵗ(y) ≃ₜ* (N : Subgroup π₁ᵉᵗ(x)))
    (he : ∀ g, (e g).val = pointedFundamentalGroupHom (W.hom ≫ aE) y x hy g) :
    let p := finiteStageGeometricCoverMap k κ E f W
    let Y : FiniteEtale Xbar := FiniteEtale.mk p
    let D := TwoPrimeSet.AbelianFirstOpenDeck sigma sigma' π U
    ∃ (z : Spec (.of Ω) ⟶ Y.left) (_hz : z ≫ Limits.pullback.snd ψ (W.hom ≫ dE) = y)
      (hx : (z ≫ p) ≫ a = x) (hY : PreGaloisCategory.IsGalois Y),
      let : PreGaloisCategory.IsGalois Y := hY
      let : IsIntegral Y.left := isIntegral_left_of_isConnected_finiteEtale Y
      let : Algebra (Xbar : Scheme).functionField Y.left.functionField :=
        finiteEtaleFunctionFieldAlgebra Y
      ∃ u : D ≃* Gal(Y.left.functionField/(Xbar : Scheme).functionField),
        ∀ g : π₁ᵉᵗ(z ≫ p),
          u (pointedTopCoverDeckProjection k κ c j (z ≫ p) x hx sigma sigma' U g) =
            finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom (z ≫ p) Y hY
              ((fiberObjEquivHom (z ≫ p) Y).symm (Over.homMk z rfl)) g := by
  intro p Y D
  have hc : ConnectedSpace Y.left := inferInstanceAs
    (ConnectedSpace ↑(Limits.pullback ψ (W.hom ≫ dE)))
  let : ConnectedSpace Y.left := hc
  let : PreGaloisCategory.IsConnected Y := isConnected_of_connectedSpace_left Y
  obtain ⟨z, hz⟩ := exists_finiteStageGeometricCoverPoint k κ E f W y
  let xg := z ≫ p
  have hp : p ≫ a = Limits.pullback.snd ψ (W.hom ≫ dE) ≫ W.hom ≫ aE :=
    finiteStageGeometricCoverMap_comp k κ E f W
  have hz' : z ≫ Limits.pullback.snd ψ (W.hom ≫ dE) = y := hz
  have hx : xg ≫ a = x := by
    change (z ≫ p) ≫ a = x
    have h := congrArg (fun t : Spec (.of Ω) ⟶ W.left => t ≫ W.hom ≫ aE) hz'
    exact (Category.assoc z p a).trans ((congrArg (fun t => z ≫ t) hp).trans
      ((Category.assoc z (Limits.pullback.snd ψ (W.hom ≫ dE)) (W.hom ≫ aE)).symm.trans
        (h.trans hy)))
  have hw : (W.hom ≫ aE) ≫ f = (W.hom ≫ dE) ≫ b := by
    simp only [Category.assoc]
    exact congrArg (fun t => W.hom ≫ t) Limits.pullback.condition.symm
  let Q := pointedTopCoverDeckProjection k κ c j xg x hx sigma sigma' U
  have hQ := pointedTopCoverDeckProjection_surjective k κ c j xg x hx sigma sigma' U
  have hker₀ := pointedTopCoverDeckProjection_ker k κ c j xg x hx sigma sigma' U
  have hrange := pointedGeometricCover_range_eq_original_preimage k E κ (X := X) (W := W.left)
    f (W.hom ≫ dE) (W.hom ≫ aE) z hw p hp y xg x hz' rfl hx hy
    (N : Subgroup π₁ᵉᵗ(x)) e he
  have hker : Q.toMonoidHom.ker = (pointedFundamentalGroupHom Y.hom z xg rfl).toMonoidHom.range :=
    hker₀.trans hrange.symm
  obtain ⟨hY, u, hu⟩ := exists_galoisCover_functionFieldDeck_of_identified_kernel xg Y z rfl
    Q.toMonoidHom hQ hker
  exact ⟨z, hz, hx, hY, u, hu⟩

end EtaleFundamentalGroups.Tame
