/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Pi1.Tame.RelativePrimaryTameCover
public import Nyll.EtaleFundamentalGroups.GaloisCovers.RelativeTameProperExtension
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenSquareCharacterDescent

/-!
# Primary characters of actual tame covering subgroups descend properly

The original character gives an actual relative primary Galois cover with tame total cover.
Its actual extension to the supplied compactification kills the proper kernel, yielding
continuous character descent. All cover extension and kernel assertions are proved
internally.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale ProCGroups

namespace EtaleFundamentalGroups.Tame

universe v

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- A characteristic-primary character of an original tame covering
subgroup descends to the actual proper compactification of that cover. -/
theorem exists_relative_primary_character_descent
    {K F E : Type} [Field K] [IsAlgClosed K]
    [Field F] [Field E] [Algebra K F] [Algebra K E]
    (M : CurveModel K F) (N : CurveModel K E)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (H : Subgroup (π₁ᵗ(M.toBase, j,
      X.genericExtensionMorphism (SeparableClosure X.functionField))))
    (B : FiniteEtale X) [IsConnected B] [ConnectedSpace B.left]
    [IsIntegral B.left] [IsNormalIntegral B.left] [IsLocallyNoetherian B.left]
    (y : Spec (.of (SeparableClosure X.functionField)) ⟶ B.left)
    (hy : y ≫ B.hom = X.genericExtensionMorphism (SeparableClosure X.functionField))
    (e : π₁ᵉᵗ(y) ≃ₜ* H.comap (tameProjection M.toBase j
      (X.genericExtensionMorphism (SeparableClosure X.functionField))).toMonoidHom)
    (he : ∀ b, (e b).val = pointedFundamentalGroupHom B.hom y _ hy b)
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hdSurj : Function.Surjective d)
    (k : B.left ⟶ N.C) [IsOpenImmersion k] [QuasiCompact k] [QuasiSeparated k]
    (hk : k ≫ d = B.hom ≫ j)
    (hkBoundary : ∀ z : N.C, z ∉ Set.range k ↔ d z ∉ Set.range j)
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {D : Type v} [Group D] [TopologicalSpace D] [DiscreteTopology D] [Finite D]
    (hD : IsPGroup p D) (χ : H →ₜ* D) :
    let η := X.genericExtensionMorphism (SeparableClosure X.functionField)
    let f := tameProjection M.toBase j η
    let q := (ContinuousMonoidHom.restrictPreimage f H).comp
      (e : π₁ᵉᵗ(y) →ₜ* H.comap f.toMonoidHom)
    ∃ ψ : π₁ᵉᵗ(y ≫ k) →ₜ* D,
      ψ.comp (fundamentalGroupHom k y) = χ.comp q := by
  intro η f q
  have : IsLocallyNoetherian N.C := LocallyOfFiniteType.isLocallyNoetherian N.toBase
  have : Smooth N.toBase := SmoothOfRelativeDimension.smooth 1 N.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral N.C := IsNormalIntegral.of_stalks N.C
    (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk N.toBase z).2)
  obtain ⟨A, hA, hP, x, hx, hrange, htame⟩ :=
    exists_relative_primary_cover_with_tame_total M.toBase j H B y hy e he p hD χ
  have : IsGalois A := hA
  obtain ⟨V, ⟨eV⟩⟩ := exists_relative_proper_extension_of_total_isTame
    M N j B A htame d hd hdSurj k hk hkBoundary p hP
  apply exists_character_descent_of_compactification_kernel k y (χ.comp q)
  rw [← hrange, pointedFundamentalGroupHom_range_eq_stabilizer A x y hx]
  intro a ha
  let z := (fiberObjEquivHom y A).symm (Over.homMk x hx)
  exact autHomOfCompIso_kernel_fixed_of_obj_iso
    (FiniteEtale.pullback k) (pullbackFiberIso k y) V A eV a ha z

end EtaleFundamentalGroups.Tame
