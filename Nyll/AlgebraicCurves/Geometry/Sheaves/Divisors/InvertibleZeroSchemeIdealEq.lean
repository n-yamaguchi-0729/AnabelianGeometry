/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleCoeffIdealLeIdealZeroSchemeIdealEq

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.OfUnitSectionSectionDualApp

/-! # Unit invariance of coefficient ideals -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

theorem coeffIdeal_eq_of_unit_smul {X : Scheme.{u}} {M : X.Modules}
    (s₁ s₂ : 𝟙_ X.Modules ⟶ M) (U : X.Opens) (a : Γ(X, U)) (ha : IsUnit a)
    (h : s₂.app U (unitSection U) = a • s₁.app U (unitSection U)) :
    coeffIdeal s₁ U = coeffIdeal s₂ U := by
  let f (s : 𝟙_ X.Modules ⟶ M) (t : Γ(Modules.tensorDual M, U)) :=
    ofUnitSection U ((sectionDual s).app U t)
  have mul (t : Γ(Modules.tensorDual M, U)) : f s₂ t = a * f s₁ t := by
    change ofUnitSection U ((MonoidalClosed.unitIsoSelf (𝟙_ X.Modules)).hom.app U
        (((MonoidalClosed.pre s₂).app (𝟙_ X.Modules)).app U t)) =
      a * ofUnitSection U ((MonoidalClosed.unitIsoSelf (𝟙_ X.Modules)).hom.app U
        (((MonoidalClosed.pre s₁).app (𝟙_ X.Modules)).app U t))
    rw [unitIsoSelf_hom_app, unitIsoSelf_hom_app, ihomEval_pre_app, ihomEval_pre_app, h,
      ihomEval_smul_left, ofUnitSection_smul]
  have mem (s : 𝟙_ X.Modules ⟶ M) (t : Γ(Modules.tensorDual M, U)) :
      f s t ∈ coeffIdeal s U := (mem_coeffIdeal_iff_dual_image s U _).mpr ⟨t, rfl⟩
  apply le_antisymm
  · intro x hx
    obtain ⟨t, rfl⟩ := (mem_coeffIdeal_iff_dual_image s₁ U x).mp hx
    exact ((coeffIdeal s₂ U).unit_mul_mem_iff_mem ha).mp ((mul t) ▸ mem s₂ t)
  · intro x hx
    obtain ⟨t, rfl⟩ := (mem_coeffIdeal_iff_dual_image s₂ U x).mp hx
    exact (show f s₂ t ∈ coeffIdeal s₁ U by
      rw [mul t]
      exact (coeffIdeal s₁ U).mul_mem_left a (mem s₁ t))

theorem IsInvertible.zeroSchemeIdeal_eq_of_app_eq_smul
    {X : Scheme.{u}} {M : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (s₁ s₂ : 𝟙_ X.Modules ⟶ M) (u : Γ(X, ⊤)) (hu : IsUnit u)
    (h : s₂.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1) = u • s₁.app ⊤
        (Scheme.Modules.toUnitSection ⊤ 1)) :
    Scheme.Modules.zeroSchemeIdeal s₁ = Scheme.Modules.zeroSchemeIdeal s₂ := by
  have same (U : X.Opens) : coeffIdeal s₁ U = coeffIdeal s₂ U := by
    let i := homOfLE (le_top : U ≤ ⊤)
    apply coeffIdeal_eq_of_unit_smul s₁ s₂ U (X.presheaf.map i.op u) (hu.map _)
    have restrict (s : 𝟙_ X.Modules ⟶ M) : s.app U (unitSection U) =
        M.presheaf.map i.op (s.app ⊤ (toUnitSection ⊤ 1)) := by
      have e := NatTrans.naturality_apply s.mapPresheaf i.op (unitSection ⊤)
      rw [map_unitSection] at e
      exact e
    rw [restrict s₂, restrict s₁, h, Modules.map_smul]
  exact le_antisymm
    (zeroSchemeIdeal_le fun U => (same U.val).le.trans
      ((hM.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq s₂).1 U))
    (zeroSchemeIdeal_le fun U => (same U.val).ge.trans
      ((hM.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq s₁).1 U))

end AlgebraicGeometry.Scheme.Modules
