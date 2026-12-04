/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerFrameGluing
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerSignedSectionFrame
public import Nyll.JacobianVarieties.Generalized.RigidifiedDivisor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealModuleTensorInvModuleIso
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerComparison

/-! # A signed Cartier root yields its actual cover on the punctured scheme -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory Scheme.Modules
open AlgebraicGeometry.GeneralizedJacobian.RigidifiedLineBundle

namespace EtaleFundamentalGroups.Kummer

variable {X Y : Scheme.{u}} {L : X.Modules} {n : ℕ}

/-- The negative Cartier factor cancels against the specified inverse module.
This is the native map used to form the fraction of the two canonical sections. -/
def signedCartierCancel {I J : X.IdealSheafData} (hJ : J.IsInvertible)
    (α : L.tensorPow n ≅ I.invModule ⊗ J.module) :
    L.tensorPow n ⊗ J.invModule ≅ I.invModule :=
  (α ⊗ᵢ Iso.refl _) ≪≫ α_ I.invModule J.module J.invModule ≪≫
    whiskerLeftIso _ hJ.nonempty_module_tensor_invModule_iso.1.some ≪≫ ρ_ _

/-- On the complement of the two effective supports the signed root
trivializes using exactly their two actual Cartier sections. -/
def signedCartierPunctureTrivialization
    (j : Y ⟶ X) {I J : X.IdealSheafData} (hI : I.IsInvertible) (hJ : J.IsInvertible)
    (α : L.tensorPow n ≅ I.invModule ⊗ J.module)
    (hI₀ : ∀ y : Y, j y ∉ I.support) (hJ₀ : ∀ y : Y, j y ∉ J.support) :
    ((Scheme.Modules.pullback j).obj L).tensorPow n ≅ 𝟙_ Y.Modules := by
  let F := Scheme.Modules.pullback j
  let β := (Scheme.Modules.pullbackTensorPowIso j L n).symm
    ⊗ᵢ (Iso.refl (F.obj J.invModule))
  let γ := β ≪≫ (Scheme.Modules.pullbackTensorObjIso j (L.tensorPow n) J.invModule).symm
    ≪≫ F.mapIso (signedCartierCancel hJ α)
  have hI' : ∀ y : Y, j y ∉ (zeroSchemeIdeal I.invModuleSection).support := by
    simpa only [hI.zeroSchemeIdeal_invModuleSection] using hI₀
  have hJ' : ∀ y : Y, j y ∉ (zeroSchemeIdeal J.invModuleSection).support := by
    simpa only [hJ.zeroSchemeIdeal_invModuleSection] using hJ₀
  let sI := (sectionRestrictionIso j hI.isInvertible_invModule I.invModuleSection hI').symm
  let sJ := (sectionRestrictionIso j hJ.isInvertible_invModule J.invModuleSection hJ').symm
  exact signedPowerTrivialization γ sI sJ

/-- A relative signed Cartier root gives a finite étale cover on the
punctured scheme. Its affine charts are those of the native power
trivialization by the two actual Cartier sections. -/
theorem exists_finiteEtale_signedCartierPuncturedCover [Y.IsSeparated]
    (j : Y ⟶ X) {I J : X.IdealSheafData} (hI : I.IsInvertible) (hJ : J.IsInvertible)
    (hL : IsInvertible L) (α : L.tensorPow n ≅ I.invModule ⊗ J.module)
    (hI₀ : ∀ y : Y, j y ∉ I.support) (hJ₀ : ∀ y : Y, j y ∉ J.support)
    (hn : 0 < n) (hnUnit : IsUnit (n : Γ(Y, ⊤))) :
    let N := (Scheme.Modules.pullback j).obj L
    let τ := signedCartierPunctureTrivialization j hI hJ α hI₀ hJ₀
    ∃ (D : AffineKummerChartData Y n) (s : ∀ i : Y, Γ(N, D.chartOpen i))
      (q : (D.gluingData (𝟙 Y)).glued ⟶ Y),
      (∀ i : Y, IsFrameOn (s i) (D.chartOpen i)) ∧
      (∀ i : Y, (D.radicand i : Γ(Y, D.chartOpen i)) =
        ofUnitSection (D.chartOpen i) (τ.hom.app (D.chartOpen i) (tensorPowSection (s i) n))) ∧
      IsFiniteEtale q ∧ ∀ i : D.cover.I₀,
        (D.gluingData (𝟙 Y)).ι i ≫ q = ((Over.pullback (𝟙 Y)).obj (D.chart i)).hom := by
  intro N τ
  obtain ⟨D, s, q, hs, hrad, _, hq, hchart⟩ :=
    AffineKummerChartData.exists_finiteEtale_glued_of_tensorPowIso
      (hL.pullback j) τ (𝟙 Y) hn hnUnit
  exact ⟨D, s, q, hs, hrad, hq, hchart⟩

end EtaleFundamentalGroups.Kummer
