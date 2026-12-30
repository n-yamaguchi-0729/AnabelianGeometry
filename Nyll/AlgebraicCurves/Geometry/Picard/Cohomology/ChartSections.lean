/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index

/-! # Moving divisors by sections on geometric fibres -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra AlgebraicCurve

namespace AlgebraicGeometry.RelPicard

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {n g r : ℕ} {k : Type u} [Field k]

/-- Base extension of a point, retaining the two projection formulas. -/
noncomputable def sectionFibrePoint (γ : SchemeHomOver (𝟙 _) c) (s : Spec (.of k) ⟶ Spec (.of R)) :
    SchemeHomOver (𝟙 _) (pullback.snd c s) :=
  ⟨pullback.lift (s ≫ γ.val) (𝟙 _)
    ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) γ.property).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))), pullback.lift_snd _ _ _⟩

variable (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 _) c)

/-- The row of marked points to subtract, viewed on the chosen function-field model. -/
noncomputable abbrev chartRemoval [IsAlgClosed k] (s : Spec (.of k) ⟶ Spec (.of R))
    {L : Type u} [Field L] [Algebra k L] (M : CurveModel k L)
    (e : M.C ≅ pullback c s) (he : e.hom ≫ pullback.snd c s = M.toBase)
    (i : Fin n) : Divisor k L :=
  ∑ j, Finsupp.single (M.pointEquivPlace
    ⟨(sectionFibrePoint (γ i j) s).val ≫ e.inv, by
      rw [Category.assoc, ← he, e.inv_hom_id_assoc]
      exact (sectionFibrePoint (γ i j) s).property⟩) 1

/-- The chart condition on a chosen fibre model. -/
def ChartSectionsAt [IsAlgClosed k] (s : Spec (.of k) ⟶ Spec (.of R))
    {L : Type u} [Field L] [Algebra k L] (M : CurveModel k L)
    (e : M.C ≅ pullback c s) (he : e.hom ≫ pullback.snd c s = M.toBase) : Prop :=
  (∃ A : Divisor k L, ∀ D, (ell D : ℤ) - ell (A - D) = Divisor.degree D + 1 - g) ∧
    ∀ D : Divisor k L, (∀ v, 0 ≤ D v) → Divisor.degree D = r →
      ∃ i, ell (D - chartRemoval γ s M e he i) = 1

/-- Existence of a fibre model satisfying the chart condition. -/
abbrev HasChartModel [IsAlgClosed k] (s : Spec (.of k) ⟶ Spec (.of R)) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (M : CurveModel k L)
    (e : M.C ≅ pullback c s) (he : e.hom ≫ pullback.snd c s = M.toBase),
    ChartSectionsAt γ s M e he

variable (c) in
/-- The chart condition on all geometric fibres. -/
def HasChartSections (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 _) c) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of R)),
    HasChartModel γ s

variable (c) in
/-- The chart condition over closed points. -/
def HasChartSectionsOverClosedPoints (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 _) c) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of R)),
    IsClosed ({s.base (IsLocalRing.closedPoint K)} : Set (Spec (.of R))) → HasChartModel γ s

end AlgebraicGeometry.RelPicard
