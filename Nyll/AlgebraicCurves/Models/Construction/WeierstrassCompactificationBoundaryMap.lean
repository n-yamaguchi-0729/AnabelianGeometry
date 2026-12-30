/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Charts.AffineChartValuation
public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassAffinePlaces
public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassAffineScheme
public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassHorizontalPole
public import Nyll.AlgebraicCurves.Models.Points.CurveModelUniquePoleMap
public import Nyll.SchemeTheory.LocalGeometry.RationalSectionCenters

/-! # The image of the boundary point of an affine Weierstrass chart -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory

namespace WeierstrassCurve

universe u

variable {k : Type u} [Field k] [CharZero k]

/-- The coordinate `x` has a pole exactly at a closed point of a smooth proper
Weierstrass model that is outside its given affine chart. -/
theorem ord_functionFieldX_neg_iff_notMem_range_of_affineChart
    (W : WeierstrassCurve k) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (M : CurveModel k W.toAffine.FunctionField)
    (j : W.affineScheme ⟶ M.C) [IsOpenImmersion j]
    (hChart : Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫
      M.C.fromSpecStalk (genericPoint M.C) =
      Spec.map (CommRingCat.ofHom
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField)) ≫ j)
    (p : closedPoints M.C) :
    (M.placeOfPoint p).ord W.toAffine.functionFieldX < 0 ↔ p.val ∉ Set.range j := by
  let F := W.toAffine.FunctionField
  let _ : Algebra (RatFunc k) F := Affine.rationalFunctionFieldAlgebra W.toAffine
  let _ : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun a =>
    (Affine.rationalFunctionFieldMap_coefficients W.toAffine a).symm
  let _ : FiniteDimensional (RatFunc k) F :=
    Module.finite_of_finrank_pos (by rw [W.affineFunctionField_finrank_ratFunc]; decide)
  let _ : DecidableEq (RatFunc k) := Classical.decEq _
  have hmem := (M.mem_range_affineChart_iff_valuationSubring _ j _ hChart p).trans
    (W.affineCoordinateRing_mem_valuationSubring_iff h₁ h₃ (M.placeOfPoint p))
  have hOrd := W.restrict_eq_placeInfty_iff_ord_affineFunctionFieldX_neg (M.placeOfPoint p)
  refine ⟨fun h hc => (hmem.mp hc) (hOrd.mpr h), fun h => hOrd.mp ?_⟩
  by_contra hRes
  exact h (hmem.mpr hRes)

omit [CharZero k] in
private theorem range_fieldPoint_eq_singleton {C : Scheme.{u}} (σ : Spec (.of k) ⟶ C) :
    Set.range σ = {σ (IsLocalRing.closedPoint k)} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact Set.mem_singleton_iff.mpr (congrArg σ (Subsingleton.elim t (IsLocalRing.closedPoint k)))
  · intro hx
    exact ⟨IsLocalRing.closedPoint k, (Set.mem_singleton_iff.mp hx).symm⟩

/-- A finite map of the proper Weierstrass models carries the actual rational
boundary section to the rational target boundary section if its horizontal
coordinate has a pole at the source boundary. -/
theorem map_affineChart_complement_section
    (W V : WeierstrassCurve k) (hW₁ : W.a₁ = 0) (hW₃ : W.a₃ = 0)
    (hV₁ : V.a₁ = 0) (hV₃ : V.a₃ = 0)
    (M : CurveModel k W.toAffine.FunctionField) (N : CurveModel k V.toAffine.FunctionField)
    (i : W.affineScheme ⟶ M.C) [IsOpenImmersion i] (j : V.affineScheme ⟶ N.C) [IsOpenImmersion j]
    (hSourceChart : Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫
      M.C.fromSpecStalk (genericPoint M.C) =
      Spec.map (CommRingCat.ofHom
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField)) ≫ i)
    (hTargetChart : Spec.map (CommRingCat.ofHom N.ffEquiv.symm.toRingHom) ≫
      N.C.fromSpecStalk (genericPoint N.C) =
      Spec.map (CommRingCat.ofHom
        (algebraMap V.toAffine.CoordinateRing V.toAffine.FunctionField)) ≫ j)
    (f : V.toAffine.FunctionField →ₐ[k] W.toAffine.FunctionField) (hfin : finrankAlong k f ≠ 0)
    (π : M.C ⟶ N.C) (hBase : π ≫ N.toBase = M.toBase)
    (hGeneric : M.C.fromSpecStalk (genericPoint M.C) ≫ π =
      Spec.map (CommRingCat.ofHom
        (M.ffEquiv.toRingHom.comp (f.toRingHom.comp N.ffEquiv.symm.toRingHom))) ≫
        N.C.fromSpecStalk (genericPoint N.C))
    (hPole : ∀ w : Place k W.toAffine.FunctionField,
      w.ord W.toAffine.functionFieldX < 0 → w.ord (f V.toAffine.functionFieldX) < 0)
    (σ : Spec (.of k) ⟶ M.C) [IsClosedImmersion σ] (hσ : σ ≫ M.toBase = 𝟙 _)
    (τ : Spec (.of k) ⟶ N.C) [IsClosedImmersion τ] (hτ : τ ≫ N.toBase = 𝟙 _)
    (hSourceBoundary : (Set.range i)ᶜ = Set.range σ)
    (hTargetBoundary : (Set.range j)ᶜ = Set.range τ) :
    σ ≫ π = τ := by
  let p : closedPoints M.C := ⟨σ (IsLocalRing.closedPoint k), by
    change IsClosed ({σ (IsLocalRing.closedPoint k)} : Set M.C)
    exact (range_fieldPoint_eq_singleton σ) ▸ σ.isClosedEmbedding.isClosed_range⟩
  let q : closedPoints N.C := ⟨τ (IsLocalRing.closedPoint k), by
    change IsClosed ({τ (IsLocalRing.closedPoint k)} : Set N.C)
    exact (range_fieldPoint_eq_singleton τ) ▸ τ.isClosedEmbedding.isClosed_range⟩
  have hp : (Set.range i)ᶜ = {p.val} := hSourceBoundary.trans (range_fieldPoint_eq_singleton σ)
  have hq : (Set.range j)ᶜ = {q.val} := hTargetBoundary.trans (range_fieldPoint_eq_singleton τ)
  have hpNotMem : p.val ∉ Set.range i := by
    change p.val ∈ (Set.range i)ᶜ
    rw [hp]
    exact Set.mem_singleton p.val
  have hSource := (W.ord_functionFieldX_neg_iff_notMem_range_of_affineChart hW₁ hW₃
    M i hSourceChart p).mpr hpNotMem
  have hTarget (r : closedPoints N.C) (hr : (N.placeOfPoint r).ord V.toAffine.functionFieldX < 0) :
      r = q := by
    have hrNotMem := (V.ord_functionFieldX_neg_iff_notMem_range_of_affineChart hV₁ hV₃
      N j hTargetChart r).mp hr
    change r.val ∈ (Set.range j)ᶜ at hrNotMem
    rw [hq] at hrNotMem
    exact Subtype.ext (Set.mem_singleton_iff.mp hrNotMem)
  have hCenter := N.eq_uniquePole_of_ord_pullback_neg M f hfin π hGeneric p q
    V.toAffine.functionFieldX (hPole (M.placeOfPoint p) hSource) hTarget
  apply Scheme.rationalSections_eq_of_center_eq N.toBase (σ ≫ π) τ _ hτ hCenter
  rw [Category.assoc, hBase, hσ]

end WeierstrassCurve
