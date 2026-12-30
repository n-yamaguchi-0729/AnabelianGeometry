/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FiniteFields.TwistedFrobenius
import Nyll.SchemeTheory.Morphisms.SmoothCurve
public import Nyll.AlgebraicCurves.Models.Construction.SmoothOpenCompactification
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.IsoCompEqOpenImmersion

/-! # Frobenius twists on open curves -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.WeilBound Stacks.EtaleCohomology Stacks.Drinfeld

namespace AlgebraicCurve

/-- Iteration respects any intertwining morphism. -/
theorem compPow_intertwine {X Y : Scheme.{u}} (j : X ⟶ Y)
    (σ : X ⟶ X) (τ : Y ⟶ Y) (h : j ≫ τ = σ ≫ j) (n : ℕ) :
    j ≫ compPow τ n = compPow σ n ≫ j := by
  induction n with
  | zero => rw [compPow, compPow, Category.comp_id, Category.id_comp]
  | succ n ih => rw [compPow, compPow, ← Category.assoc, h, Category.assoc, ih, Category.assoc]

/-- Extension to a smooth proper curve preserves a period of an automorphism. -/
theorem exists_periodic_extension
    {k : Type u} [Field k] {Z X : Scheme.{u}} [IsIntegral Z] [Nonempty X]
    (r : Z ⟶ Spec (.of k)) [IsProper r] [SmoothOfRelativeDimension 1 r]
    (j : X ⟶ Z) [IsOpenImmersion j] (σ : X ≅ X) (hσ : σ.hom ≫ j ≫ r = j ≫ r)
    {n : ℕ} (hn : compPow σ.hom n = 𝟙 X) :
    ∃ τ : Z ≅ Z, τ.hom ≫ r = r ∧ j ≫ τ.hom = σ.hom ≫ j ∧ compPow τ.hom n = 𝟙 Z := by
  have : Smooth r := SmoothOfRelativeDimension.smooth 1 r
  let a := j.isoOpensRange.inv ≫ σ.hom ≫ j
  have ha : a ≫ r = j.opensRange.ι ≫ r := by
    dsimp only [a]
    rw [Category.assoc, Category.assoc, hσ, ← Category.assoc,
      Scheme.Hom.isoOpensRange_inv_comp]
  obtain ⟨τ, ht, he⟩ := Scheme.exists_iso_comp_eq_of_isOpenImmersion_of_isProper
    r r j.opensRange (Set.range_nonempty j) a ha
  have hj : j ≫ τ.hom = σ.hom ≫ j :=
    (congrArg (· ≫ τ.hom) j.isoOpensRange_hom_ι.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (j.isoOpensRange.hom ≫ ·) he).trans
        (Iso.hom_inv_id_assoc _ _)))
  refine ⟨τ, ht, hj, ?_⟩
  have : IsIntegral X := isIntegral_of_isOpenImmersion j
  have : IsDominant j := j.isDominant_of_isOpenImmersion
  refine ext_of_isDominant_of_isSeparated r ?_ j ?_
  · rw [compPow_comp_eq r τ.hom ht n, Category.id_comp]
  · rw [compPow_intertwine j σ.hom τ.hom hj, hn, Category.comp_id, Category.id_comp]

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- Each finite order automorphism of a smooth separated integral curve
over a finite field agrees somewhere with a positive power of Frobenius.
No geometric connectedness or properness is required. -/
theorem exists_twisted_point
    {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [IsSeparated f] [QuasiCompact f] [SmoothOfRelativeDimension 1 f]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) (hq : Fintype.card k = p ^ e)
    (σ : X ≅ X) (hσ : σ.hom ≫ f = f) {n : ℕ} (hn : 0 < n)
    (hσn : compPow σ.hom n = 𝟙 X) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosure k Ω)
      (_ : CharP Ω p) (d : ℕ), 0 < d ∧ ∃ z : Spec (.of Ω) ⟶ X,
        z ≫ f = baseMap k Ω ∧
          z ≫ σ.hom = Spec.map (CommRingCat.ofHom (iterateFrobenius Ω p (e * d))) ≫ z := by
  let : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
  obtain ⟨M, j, hj, hb, _⟩ := exists_curveModel_openImmersion_of_smooth_curve k f
  obtain ⟨τ, ht, he, ht'⟩ :=
    exists_periodic_extension M.toBase j σ (by rw [hb, hσ]) hσn
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsCurve k M.toBase := SmoothOfRelativeDimension.isCurve M.toBase
  obtain ⟨Ω, _, _, _, _, d, hd, t, hi, hb', ht''⟩ := exists_twisted_point_in_open
    M.toBase p e hq τ ht hn ht' j.opensRange (Set.range_nonempty j)
  let z := IsOpenImmersion.lift j t hi
  have hz : z ≫ j = t := IsOpenImmersion.lift_fac j t hi
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, d, hd, z, ?_, ?_⟩
  · rw [← hb, ← Category.assoc, hz, hb']
  · rw [← cancel_mono j, Category.assoc, ← he, ← Category.assoc, hz, ht'',
      Category.assoc, hz]

end AlgebraicCurve
