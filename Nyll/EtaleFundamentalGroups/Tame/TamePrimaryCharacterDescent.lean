/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Tame.TamePrimaryCharacterCover
public import Nyll.EtaleFundamentalGroups.GaloisCovers.TamePGroupCompactificationEtale
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenSquareCharacterDescent
public import Nyll.EtaleFundamentalGroups.Tame.TameCompactificationProjection

/-!
# Actual characteristic-primary tame characters descend to the proper curve

The original character produces its original tame primary cover. Its constructed
compactification is finite etale. The actual open square then kills the compactification
kernel and gives continuous descent along the canonical tame-to-proper map. No
cover-extension hypothesis is supplied.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.Tame

universe v

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

local instance curveModelNormal
    {K F : Type} [Field K] [Field F] [Algebra K F] (M : CurveModel K F) :
    IsNormalIntegral M.C := by
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  exact IsNormalIntegral.of_stalks M.C
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase x).2)

/-- Every original finite characteristic-primary tame character factors
through the actual proper compactification map. -/
theorem exists_primary_tame_character_descent
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {B : Type v} [Group B] [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    (hB : IsPGroup p B)
    (χ : π₁ᵗ(M.toBase, j,
      X.genericExtensionMorphism (SeparableClosure X.functionField)) →ₜ* B) :
    ∃ ψ : π₁ᵉᵗ(X.genericExtensionMorphism (SeparableClosure X.functionField) ≫ j) →ₜ* B,
      ψ.comp (tameCompactificationProjection M.toBase j) = χ := by
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  let η := X.genericExtensionMorphism (SeparableClosure X.functionField)
  obtain ⟨W, hW, htame, hP, x, hx, hrange⟩ :=
    exists_tame_primary_cover_of_character M.toBase j p hB χ
  have : IsGalois W := hW
  have : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  obtain ⟨N, d, k, _hd, hfinite, hk, hsquare, hb⟩ :=
    exists_etale_compactification_of_isTame_isPGroup M j W htame p hP
  have : IsFiniteEtale d := hfinite
  have : IsOpenImmersion k := hk
  let φ := χ.comp (tameProjection M.toBase j η)
  have hker : (fundamentalGroupHom j η).toMonoidHom.ker ≤ φ.toMonoidHom.ker :=
    character_kernel_contains_compactification_kernel_of_etale_square
      j W d k hsquare hb η x hx φ hrange
  obtain ⟨ψ, hψ⟩ := exists_character_descent_of_compactification_kernel j η φ hker
  refine ⟨ψ, ?_⟩
  apply ContinuousMonoidHom.ext
  intro g
  obtain ⟨a, rfl⟩ := tameProjection_surjective M.toBase j η g
  change ψ (tameCompactificationProjection M.toBase j (tameProjection M.toBase j η a)) =
    χ (tameProjection M.toBase j η a)
  rw [tameCompactificationProjection_apply_projection]
  exact DFunLike.congr_fun hψ a

/-- Original finite characteristic-primary character pullback from the
proper curve to the tame group is bijective. -/
theorem primary_tame_character_pullback_bijective
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {B : Type v} [Group B] [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    (hB : IsPGroup p B) :
    Function.Bijective (fun ψ :
      π₁ᵉᵗ(X.genericExtensionMorphism (SeparableClosure X.functionField) ≫ j) →ₜ* B =>
        ψ.comp (tameCompactificationProjection M.toBase j)) := by
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  constructor
  · intro ψ θ h
    apply ContinuousMonoidHom.ext
    intro a
    obtain ⟨g, rfl⟩ := tameCompactificationProjection_surjective M.toBase j a
    exact DFunLike.congr_fun h g
  · intro χ
    exact exists_primary_tame_character_descent M j p hB χ

end EtaleFundamentalGroups.Tame
