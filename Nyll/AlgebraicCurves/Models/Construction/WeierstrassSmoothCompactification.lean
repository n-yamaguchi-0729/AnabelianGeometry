/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseIsRational
public import Nyll.AlgebraicCurves.Models.Construction.GeometricallyIntegralOfConstants
public import Nyll.AlgebraicCurves.Models.Construction.SmoothOpenCompactification
public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassAffineScheme
public import Nyll.AlgebraicCurves.Models.Sections.RationalSectionBoundaryPlace

/-! # Smooth proper compactification of the affine Weierstrass scheme -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory Polynomial TopologicalSpace

namespace WeierstrassCurve

universe u

variable {K : Type u} [Field K]

/-- The scheme point of a pair of coordinates satisfying the equation. -/
def affineSchemeRationalPoint (W : WeierstrassCurve K) {x y : K}
    (h : W.toAffine.Equation x y) : Spec (.of K) ⟶ W.affineScheme :=
  Spec.map (CommRingCat.ofHom (AdjoinRoot.evalEval h))

/-- Evaluation at a point is a section of the original coefficient morphism. -/
theorem affineSchemeRationalPoint_comp_base (W : WeierstrassCurve K) {x y : K}
    (h : W.toAffine.Equation x y) :
    W.affineSchemeRationalPoint h ≫ W.affineSchemeToBase = 𝟙 _ := by
  rw [affineSchemeRationalPoint, ← Spec.map_comp]
  have hc : CommRingCat.ofHom (algebraMap K W.toAffine.CoordinateRing) ≫
      CommRingCat.ofHom (AdjoinRoot.evalEval h) = 𝟙 (CommRingCat.of K) := by
    ext a
    let hEval : W.toAffine.polynomial.evalEval x y = 0 := h
    change AdjoinRoot.evalEval hEval (AdjoinRoot.of _ (C a)) = a
    rw [← AdjoinRoot.mk_C, AdjoinRoot.evalEval_mk]
    simp only [Polynomial.evalEval_C, Polynomial.eval_C]
  rw [hc, Spec.map_id]

/-- The affine scheme fraction-field comparison preserves the original
coefficients of the Weierstrass equation. -/
theorem affineSchemeFunctionFieldEquiv_base (W : WeierstrassCurve K) (a : K) :
    W.affineSchemeFunctionFieldEquiv (algebraMap K W.toAffine.FunctionField a) =
      baseToFunctionField W.affineSchemeToBase a := by
  let R := CommRingCat.of W.toAffine.CoordinateRing
  let : IsDomain R := inferInstanceAs (IsDomain W.toAffine.CoordinateRing)
  let : Algebra R (Spec R).functionField := AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec R
  let e := W.affineSchemeFunctionFieldEquiv
  have h := e.commutes (algebraMap K R a)
  exact h.trans (by
    let f : CommRingCat.of K ⟶ R := CommRingCat.ofHom (algebraMap K W.toAffine.CoordinateRing)
    let g := (Spec R).presheaf.germ ⊤ (genericPoint (Spec R)) trivial
    change (f ≫ (Scheme.ΓSpecIso R).inv ≫ g).hom a =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (Spec.map f).appTop ≫ g).hom a
    rw [← Category.assoc f, ← Category.assoc (Scheme.ΓSpecIso (.of K)).inv,
      Scheme.ΓSpecIso_inv_naturality])

/-- A smooth affine Weierstrass curve with a specified rational point embeds
in a geometrically integral proper smooth model. The actual defining affine
scheme and its coefficient morphism are preserved by the embedding. -/
theorem exists_geometricallyIntegral_affineScheme_compactification [PerfectField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (h₂ : (2 : K) ≠ 0)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) {x y : K} (h : W.toAffine.Equation x y) :
    let _ : Algebra K W.affineScheme.functionField :=
      (baseToFunctionField W.affineSchemeToBase).toAlgebra
    ∃ (M : CurveModel K W.affineScheme.functionField) (j : W.affineScheme ⟶ M.C),
      IsOpenImmersion j ∧ j ≫ M.toBase = W.affineSchemeToBase ∧
        GeometricallyIntegral M.toBase := by
  intro hAlg
  let f := W.affineSchemeToBase
  let : SmoothOfRelativeDimension 1 f := W.smoothOfRelativeDimension_affineSchemeToBase h₂ h₁ h₃
  obtain ⟨M, j, hj, hbase, _⟩ := exists_curveModel_openImmersion_of_smooth_curve K f
  let σ := W.affineSchemeRationalPoint h ≫ j
  have hσ : σ ≫ M.toBase = 𝟙 _ := by
    change (W.affineSchemeRationalPoint h ≫ j) ≫ M.toBase = _
    rw [Category.assoc, hbase, W.affineSchemeRationalPoint_comp_base h]
  let : IsProper M.toBase := M.isProper
  let : IsClosedImmersion (σ ≫ M.toBase) := hσ.symm ▸ inferInstance
  let : IsClosedImmersion σ := IsClosedImmersion.of_comp σ M.toBase
  let z := σ (IsLocalRing.closedPoint K)
  have hz : IsClosed ({z} : Set M.C) := by
    have hrange : Set.range σ = {z} := by
      ext a
      constructor
      · rintro ⟨t, rfl⟩
        exact Set.mem_singleton_iff.mpr
          (congrArg σ (Subsingleton.elim t (IsLocalRing.closedPoint K)))
      · intro ha
        exact ⟨IsLocalRing.closedPoint K, (Set.mem_singleton_iff.mp ha).symm⟩
    rw [← hrange]
    exact σ.isClosedEmbedding.isClosed_range
  let P := M.placeOfPoint ⟨z, hz⟩
  have hP : P.IsRational := M.isRational_placeOfPoint_of_section σ hσ ⟨z, hz⟩ rfl
  let hc : IsCurveOver K W.affineScheme.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one f (RingEquiv.refl _) (fun _ => rfl)
  let : HasPrincipalDivisors K W.affineScheme.functionField := hc.toHasPrincipalDivisors
  have hC := constantsAreBase_of_exists_isRational P hP
    (by rw [Place.deg_eq_one_of_isRational hP]; exact one_ne_zero)
  exact ⟨M, j, hj, hbase, M.geometricallyIntegral_of_constantsAreBase hC⟩

end WeierstrassCurve
