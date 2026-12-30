module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ProjectiveLine.GaloisDescent
public import Nyll.AlgebraicCurves.Models.Rational.ProjectiveLineStandardPlace
public import Nyll.AnabelianGeometry.KummerTheory.CyclicBoundaryLabelAssembly

/-! # The global cyclic matching on the actual projective model boundaries -/

public section

noncomputable section

open CategoryTheory AnabelianGeometry.ProjectiveLine AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicCurve

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra Classical.propDecidable

/-- The actual named projective labels and the actual rational model places
have the same boundary membership. -/
theorem namedOpenProjectiveLabel_mem_iff
    {K : Type} [Field K] {U : Scheme} (j : U ⟶ (projectiveLineRatFuncModel K).C)
    (S : Finset (Projectivization K (K × K)))
    (hS : ∀ x, x ∈ S ↔ projectiveRationalPoint x ∉ Set.range j)
    (x : Projectivization K (K × K)) :
    x ∈ S ↔ (projectiveLineRatFuncModel K).placeOfPoint
      ⟨projectiveRationalPoint x, isClosed_singleton_rationalPuncturePoint x.rep x.rep_ne_zero⟩ ∈
        (projectiveLineRatFuncModel K).openBoundaryPlaces j := by
  let M := projectiveLineRatFuncModel K
  let y : closedPoints M.C :=
    ⟨projectiveRationalPoint x, isClosed_singleton_rationalPuncturePoint x.rep x.rep_ne_zero⟩
  rw [hS]
  change y.val ∉ Set.range j ↔ (M.placeEquiv.symm (M.placeOfPoint y)).val ∉ Set.range j
  rw [← M.placeEquiv_apply, M.placeEquiv.symm_apply_apply]

/-- The actual named finite point is omitted exactly when its standard
evaluation place belongs to the same open's boundary. -/
theorem namedOpenAffineProjectiveLabel_mem_iff
    {K : Type} [Field K] {U : Scheme} (j : U ⟶ (projectiveLineRatFuncModel K).C)
    (S : Finset (Projectivization K (K × K)))
    (hS : ∀ x, x ∈ S ↔ projectiveRationalPoint x ∉ Set.range j) (a : K) :
    affinePoint a ∈ S ↔ RationalFunctionField.placeOfPoint K a ∈
      (projectiveLineRatFuncModel K).openBoundaryPlaces j := by
  rw [namedOpenProjectiveLabel_mem_iff j S hS]
  let M := projectiveLineRatFuncModel K
  have hp : (a, (1 : K)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  let x : closedPoints M.C := ⟨projectiveRationalPoint (affinePoint a),
    isClosed_singleton_rationalPuncturePoint _ (affinePoint a).rep_ne_zero⟩
  have hx : M.placeOfPoint x = literalRationalPuncturePlace K (a, 1) hp := by
    apply congrArg M.placeOfPoint
    apply Subtype.ext
    exact projectiveRationalPoint_mk (a, 1) hp
  change M.placeOfPoint x ∈ _ ↔ _
  rw [hx, literalRationalPuncturePlace_eq_placeOfPoint K (a, 1) hp one_ne_zero, div_one]

/-- The actual named point at infinity is omitted exactly when the original
infinite place belongs to the same open's boundary. -/
theorem namedOpenInfinityProjectiveLabel_mem_iff
    {K : Type} [Field K] {U : Scheme} (j : U ⟶ (projectiveLineRatFuncModel K).C)
    (S : Finset (Projectivization K (K × K)))
    (hS : ∀ x, x ∈ S ↔ projectiveRationalPoint x ∉ Set.range j) :
    infinityPoint ∈ S ↔ RationalFunctionField.placeInfty K ∈
      (projectiveLineRatFuncModel K).openBoundaryPlaces j := by
  rw [namedOpenProjectiveLabel_mem_iff j S hS]
  let M := projectiveLineRatFuncModel K
  have hp : ((1 : K), (0 : K)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  let x : closedPoints M.C := ⟨projectiveRationalPoint infinityPoint,
    isClosed_singleton_rationalPuncturePoint _ (infinityPoint (K := K)).rep_ne_zero⟩
  have hx : M.placeOfPoint x = literalRationalPuncturePlace K (1, 0) hp := by
    apply congrArg M.placeOfPoint
    apply Subtype.ext
    exact projectiveRationalPoint_mk (1, 0) hp
  change M.placeOfPoint x ∈ _ ↔ _
  rw [hx, literalRationalPuncturePlace_eq_placeInfty K (1, 0) hp rfl]

private theorem cyclicLabel_eq_affinePoint
    {K : Type} [Field K] (x : Projectivization K (K × K)) (hx : x.rep.2 ≠ 0) :
    x = affinePoint (x.rep.1 / x.rep.2) := by
  calc
    x = Projectivization.mk K x.rep x.rep_ne_zero := x.mk_rep.symm
    _ = affinePoint (x.rep.1 / x.rep.2) := by
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      exact ⟨x.rep.2, Prod.ext (mul_div_cancel₀ _ hx) (mul_one _)⟩

private theorem cyclicLabel_eq_infinityPoint
    {K : Type} [Field K] (x : Projectivization K (K × K)) (hx : x.rep.2 = 0) :
    x = infinityPoint := by
  calc
    x = Projectivization.mk K x.rep x.rep_ne_zero := x.mk_rep.symm
    _ = infinityPoint := by
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      exact ⟨x.rep.1, Prod.ext (mul_one _) ((mul_zero _).trans hx.symm)⟩

/-- A literal finite projective label retains its coordinate in its original
homogeneous representative. -/
theorem cyclicLabel_rep_of_affinePoint
    {K : Type} [Field K] (x : Projectivization K (K × K)) (a : K)
    (hx : x = affinePoint a) : x.rep.2 ≠ 0 ∧ x.rep.1 / x.rep.2 = a := by
  have h : x.rep.2 ≠ 0 := by
    intro h0
    exact affinePoint_ne_infinityPoint a (hx.symm.trans (cyclicLabel_eq_infinityPoint x h0))
  exact ⟨h, affinePoint_injective ((cyclicLabel_eq_affinePoint x h).symm.trans hx)⟩

/-- The original representative of the infinite label has zero second
coordinate. -/
theorem cyclicLabel_rep_of_infinityPoint
    {K : Type} [Field K] (x : Projectivization K (K × K)) (hx : x = infinityPoint) :
    x.rep.2 = 0 := by
  by_contra h
  exact affinePoint_ne_infinityPoint (x.rep.1 / x.rep.2)
    ((cyclicLabel_eq_affinePoint x h).symm.trans hx)

private def optionCyclicProjectiveLabels
    {K : Type} [Field K] (S : Finset (Projectivization K (K × K))) (E : Finset K)
    (hInf : (infinityPoint : Projectivization K (K × K)) ∈ S)
    (hE : ∀ r : K, affinePoint r ∈ S ↔ r ∈ E) : Option E ≃ S := by
  let f : Option E → S := fun q => q.elim ⟨infinityPoint, hInf⟩
    (fun a => ⟨affinePoint a.val, (hE a.val).mpr a.property⟩)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (_ | a) (_ | b) h
    · rfl
    · exact (affinePoint_ne_infinityPoint b.val (congrArg Subtype.val h).symm).elim
    · exact (affinePoint_ne_infinityPoint a.val (congrArg Subtype.val h)).elim
    · exact congrArg some (Subtype.ext (affinePoint_injective (congrArg Subtype.val h)))
  · intro x
    by_cases h : x.val.rep.2 = 0
    · exact ⟨none, Subtype.ext (cyclicLabel_eq_infinityPoint x.val h).symm⟩
    · let r := x.val.rep.1 / x.val.rep.2
      have hr : x.val = affinePoint r := cyclicLabel_eq_affinePoint x.val h
      have hmem : r ∈ E := (hE r).mp (hr ▸ x.property)
      exact ⟨some ⟨r, hmem⟩, Subtype.ext hr.symm⟩

/-- Transport the single matching of the original finite cover labels to
the original projective configurations, with their infinity and all finite
labels still given by the same native points. -/
theorem exists_cyclicCover_projectiveLabelMatching
    {K : Type} [Field K] (S T : Finset (Projectivization K (K × K))) (E₁ E₂ : Finset K)
    (hinfS : (infinityPoint : Projectivization K (K × K)) ∈ S)
    (hinfT : (infinityPoint : Projectivization K (K × K)) ∈ T)
    (hs : ∀ r : K, affinePoint r ∈ S ↔ r ∈ E₁) (ht : ∀ r : K, affinePoint r ∈ T ↔ r ∈ E₂)
    (H : E₁ ≃ E₂) :
    ∃ (τ : S ≃ T) (i : S) (label : E₁ → S),
      i.val = infinityPoint ∧ (τ i).val = infinityPoint ∧
      (∀ x, (label x).val = affinePoint x.val) ∧
      ∀ x, (τ (label x)).val = affinePoint (H x).val := by
  let A := optionCyclicProjectiveLabels S E₁ hinfS hs
  let B := optionCyclicProjectiveLabels T E₂ hinfT ht
  let τ := (A.symm.trans (Equiv.optionCongr H)).trans B
  have hτ (x : Option E₁) : τ (A x) = B ((Equiv.optionCongr H) x) := by
    change B ((Equiv.optionCongr H) (A.symm (A x))) = _
    rw [A.symm_apply_apply]
  refine ⟨τ, A none, fun x => A (some x), rfl, ?_, fun _ => rfl, ?_⟩
  · exact congrArg Subtype.val (hτ none)
  · intro x
    exact congrArg Subtype.val (hτ (some x))

end AnabelianGeometry.KummerTheory
