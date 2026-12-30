/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.IsLFPSurjPicardZeroPresheaf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Limits.AffineLimitLocallyOfFiniteType

/-! # Finite type from descent of affine points -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u v w

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian AffineLimit

section Descent

variable {R : Type u} [CommRing R] {G : (Over (Spec (.of R)))ᵒᵖ ⥤ Type v}
  {H : (Over (Spec (.of R)))ᵒᵖ ⥤ Type w}

theorem finiteStage_of_equiv (e : ∀ X, G.obj (op X) ≃ H.obj (op X))
    (nat : ∀ {X Y : Over (Spec (.of R))} (f : X ⟶ Y) (y : G.obj (op Y)),
      e X (G.map f.op y) = H.map f.op (e Y y))
    (stages : IsLFPSurj H) : IsLFPSurj G := by
  intro A _ _ a
  obtain ⟨B, fg, y, eq⟩ := stages A (e _ a)
  refine ⟨B, fg, (e _).symm y, (e _).injective ?_⟩
  rw [nat, Equiv.apply_symm_apply]
  exact eq

theorem finiteType_of_affine_stages (X : Over (Spec (.of R)))
    (stages : IsLFPSurj (yoneda.obj X)) : LocallyOfFiniteType X.hom := by
  apply locallyOfFiniteType_of_forall_exists_fg_factor
  intro A _ _ a ha
  let x : specOver R A ⟶ X := Over.homMk a ha
  obtain ⟨B, fg, b, eq⟩ := stages A x
  change specOverOfSubalgebra R B ≫ b = x at eq
  exact ⟨B, fg, b.left, Over.w b, congrArg (fun g => g.left) eq⟩

end Descent

theorem locallyOfFiniteType_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) :
    LocallyOfFiniteType D.toBase :=
  finiteType_of_affine_stages (Over.mk D.toBase)
    (finiteStage_of_equiv (G := yoneda.obj (Over.mk D.toBase))
      (H := relSubPicPresheaf c ε (algEquivZeroCut c ε))
      (fun X => h.witness.homEquiv (X := X)) (fun f g => h.witness.homEquiv_comp f g)
      (isLFPSurj_relSubPicPresheaf_algEquivZeroCut R c ε h𝔉))

end AlgebraicGeometry.RelPicard

end
