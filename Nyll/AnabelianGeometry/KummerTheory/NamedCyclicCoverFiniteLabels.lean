module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Models.Rational.ProjectiveLineRatFuncModel
public import Nyll.AnabelianGeometry.KummerTheory.RationalCyclicBoundaryLabels

/-! # The finite label set of the actual named cyclic cover -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicCurve.RationalFunctionField AlgebraicGeometry.ProjSpace
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] Classical.propDecidable MvPolynomial.gradedAlgebra

/-- The actual affine rational boundary labels form a finite set, whose
membership is exactly membership of the original finite place. -/
theorem exists_openBoundary_finiteCoordinates
    {k : Type} [Field k] {U : Scheme} [Nonempty U]
    (j : U ⟶ (projectiveLineRatFuncModel k).C) [IsOpenImmersion j] :
    ∃ E : Finset k, ∀ r : k, r ∈ E ↔
      placeOfPoint k r ∈ (projectiveLineRatFuncModel k).openBoundaryPlaces j := by
  classical
  let M := projectiveLineRatFuncModel k
  have h := (M.openBoundaryPlaces_finite j).preimage (placeOfPoint_injective k).injOn
  exact ⟨h.toFinset, fun r => h.mem_toFinset⟩

/-- The finite base coordinates retain all original boundary labels except
the designated infinite label. -/
theorem finiteBasePlace_mem_iff_of_labels
    {k I : Type} [Field k] {U : Scheme} (j : U ⟶ (projectiveLineRatFuncModel k).C)
    (B : I ≃ (projectiveLineRatFuncModel k).openBoundaryPlaces j) (b : I)
    (f : {i : I // i ≠ b} → k)
    (hinf : (B b).val = placeInfty k)
    (hfin : ∀ i : {i : I // i ≠ b}, (B i.val).val = placeOfPoint k (f i)) :
    ∀ r : k, placeOfPoint k r ∈ (projectiveLineRatFuncModel k).openBoundaryPlaces j ↔
      ∃ i, r = f i := by
  classical
  intro r
  constructor
  · intro hr
    let i := B.symm ⟨placeOfPoint k r, hr⟩
    have hi : (B i).val = placeOfPoint k r := congrArg Subtype.val (B.apply_symm_apply _)
    have hib : i ≠ b := by
      intro he
      apply placeOfPoint_ne_placeInfty k r
      exact hi.symm.trans ((congrArg (fun j => (B j).val) he).trans hinf)
    exact ⟨⟨i, hib⟩, placeOfPoint_injective k (hi.symm.trans (hfin ⟨i, hib⟩))⟩
  · rintro ⟨i, rfl⟩
    rw [← hfin i]
    exact (B i.val).property

/-- The actual finite cover boundary labels are exactly the roots of the
actual finite base labels under the same power map. -/
theorem exists_namedCyclicCover_finiteCoordinates
    {k I : Type} [Field k] {U : Scheme}
    (j : U ⟶ (projectiveLineRatFuncModel k).C) [IsOpenImmersion j]
    (p : (projectiveLineRatFuncModel k).C ⟶ (projectiveLineRatFuncModel k).C)
    [Nonempty (pullback p j : Scheme)] (n : ℕ+)
    (hplaces : ∀ y : closedPoints (projectiveLineRatFuncModel k).C,
      ∃ hy : p.base y.val ∈ closedPoints (projectiveLineRatFuncModel k).C,
        (projectiveLineRatFuncModel k).placeOfPoint ⟨p.base y.val, hy⟩ =
          ((projectiveLineRatFuncModel k).placeOfPoint y).restrictAlong
            (ratFuncPowerHom k n n.pos) (ratFuncPowerHom_isIntegral k n n.pos))
    (b : I → k)
    (hbase : ∀ a : k, placeOfPoint k a ∈ (projectiveLineRatFuncModel k).openBoundaryPlaces j ↔
      ∃ i, a = b i) :
    ∃ E : Finset k,
      (∀ r : k, r ∈ E ↔ placeOfPoint k r ∈
        (projectiveLineRatFuncModel k).openBoundaryPlaces (pullback.fst p j)) ∧
      (∀ i (r : k), r ^ (n : ℕ) = b i → r ∈ E) ∧
      ∀ r : E, ∃ i, r.val ^ (n : ℕ) = b i := by
  obtain ⟨E, hE⟩ := exists_openBoundary_finiteCoordinates (pullback.fst p j)
  have h (r : k) : r ∈ E ↔ ∃ i, r ^ (n : ℕ) = b i :=
    (hE r).trans ((rationalCyclicModel_finiteLabel_mem_boundary_iff j p n n.pos hplaces r).trans
      (hbase (r ^ (n : ℕ))))
  exact ⟨E, hE, fun i r hr => (h r).mpr ⟨i, hr⟩, fun r => (h r.val).mp r.property⟩

end AnabelianGeometry.KummerTheory
