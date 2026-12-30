/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.IdealProductDivisor
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.IEqProdKerGraphSupportedIn

/-! # Sums of point divisors on a smooth relative curve -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

theorem exists_I_eq_prodKerGraph
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {r : ℕ} {T : Scheme.{u}} {g : T ⟶ S} (a : Fin r → (T ⟶ 𝒞)) (ha : ∀ i, a i ≫ f = g) :
    ∃ D : RelEffCartierDiv f r g, D.I = prodKerGraph f a ha := by
  have : SmoothOfRelativeDimension 1 ((⊤ : 𝒞.Opens).ι ≫ f) := by
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + 1) ((⊤ : 𝒞.Opens).ι ≫ f))
  obtain ⟨D, eq, _⟩ := exists_I_eq_prodKerGraph_and_supportedIn ⊤ a ha (fun _ _ _ => trivial)
  exact ⟨D, eq⟩

end AlgebraicGeometry.RelEffCartierDiv
