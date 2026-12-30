/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.IdealProductDivisor
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.SupportedInComapEq
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedRestriction
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap

/-! # Multiplying divisor ideals on the smooth locus -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

theorem exists_supportedIn_I_eq_mul_of_supportedIn
    {𝒳 S : Scheme.{u}} {f : 𝒳 ⟶ S} [IsSeparated f] (U : 𝒳.Opens) [SmoothOfRelativeDimension 1 (U.ι
      ≫ f)]
    {r s : ℕ} {T : Scheme.{u}} {g : T ⟶ S}
    (D : RelEffCartierDiv f r g) (E : RelEffCartierDiv f s g) (hD : D.SupportedIn U) (hE :
      E.SupportedIn U) :
    ∃ F : RelEffCartierDiv f (r + s) g, F.I = D.I * E.I ∧ F.SupportedIn U := by
  let j := openProdMap f U g
  have inside : ((D.I * E.I).support : Set ↥(pullback f g)) ⊆ Set.range j := by
    unfold j
    rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup, range_openProdMap]
    exact Set.union_subset hD hE
  obtain ⟨G, eq⟩ := exists_I_eq_mul (restrictToOpen f U D hD) (restrictToOpen f U E hE)
  have localEq : G.I = (D.I * E.I).comap j := by
    rw [Stacks.IdealSheaf.comap_mul]
    exact eq
  obtain ⟨F, loc, _, image⟩ := exists_supportedIn_comap_eq_of_isSeparated U G
  exact ⟨F, image.trans ((congrArg (fun I => Scheme.IdealSheafData.map I j) localEq).trans
    (map_comap_of_support_in_range _ j inside)), loc⟩

end AlgebraicGeometry.RelEffCartierDiv
