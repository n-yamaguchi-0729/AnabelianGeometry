/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme

/-! # Comparing zero schemes by their local coefficients -/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

/-- It suffices to match the values of local functionals on affine opens.
The matching functional can depend on both the open and the test. -/
theorem zeroSchemeIdeal_le_of_coeff (s : 𝟙_ X.Modules ⟶ M) (t : 𝟙_ X.Modules ⟶ N)
    (matchCoeff : ∀ (U : X.affineOpens) φ, ∃ ψ, coeff s U.val φ = coeff t U.val ψ) :
    zeroSchemeIdeal s ≤ zeroSchemeIdeal t := by
  apply le_zeroSchemeIdeal
  intro J contains
  apply zeroSchemeIdeal_le
  intro U
  unfold coeffIdeal
  apply Ideal.span_le.mpr
  rintro _ ⟨φ, rfl⟩
  obtain ⟨ψ, e⟩ := matchCoeff U φ
  rw [e]
  exact contains U (coeff_mem_coeffIdeal t U.val ψ)

theorem zeroSchemeIdeal_comp_le {M' : X.Modules} (s : 𝟙_ X.Modules ⟶ M) (f : M ⟶ M') :
    zeroSchemeIdeal (s ≫ f) ≤ zeroSchemeIdeal s :=
  zeroSchemeIdeal_le_of_coeff _ _ fun U φ =>
    ⟨(restrictFunctor U.val.ι).map f ≫ φ, rfl⟩

theorem zeroSchemeIdeal_comp_eq_of_retraction (s : 𝟙_ X.Modules ⟶ M)
    (f : M ⟶ N) (g : N ⟶ M) (e : f ≫ g = 𝟙 M) :
    zeroSchemeIdeal (s ≫ f) = zeroSchemeIdeal s := by
  apply le_antisymm (zeroSchemeIdeal_comp_le s f)
  calc
    zeroSchemeIdeal s = zeroSchemeIdeal ((s ≫ f) ≫ g) := by
      rw [Category.assoc, e, Category.comp_id]
    _ ≤ _ := zeroSchemeIdeal_comp_le _ _

theorem zeroSchemeIdeal_comp_eq_of_isIso {M' : X.Modules}
    (s : 𝟙_ X.Modules ⟶ M) (f : M ⟶ M') [IsIso f] :
    zeroSchemeIdeal (s ≫ f) = zeroSchemeIdeal s :=
  zeroSchemeIdeal_comp_eq_of_retraction s f (inv f) (IsIso.hom_inv_id f)

end AlgebraicGeometry.Scheme.Modules
