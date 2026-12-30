/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AllGenusAbelianFaithfulness
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint

/-! # Uniqueness from the full geometric abelian action -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve SchemeTheory ProCGroups.Abelian EtaleFundamentalGroups.Inertia
open AlgebraicGeometry.SmoothProperCurve

namespace AnabelianGeometry.WeightFiltration

/-- Faithfulness on automorphisms gives uniqueness of isomorphisms by their abelian action. -/
theorem openCurveIso_eq_of_automorphism_faithful
    {K Ω : Type} [Field K] [Field Ω] [IsSepClosed Ω]
    {U : Scheme} [ConnectedSpace U] (f : U ⟶ Spec (.of K))
    (x : Spec (.of Ω) ⟶ U)
    (hFaithful : ∀ (A : U ≅ U) (_ : A.hom ≫ f = f)
      (t : fiber (x ≫ A.hom) ≅ fiber x),
      TopologicalAbelianization.map
          ((ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
            (fundamentalGroupHom A.hom x)) =
        ContinuousMonoidHom.id (TopologicalAbelianization (π₁ᵉᵗ(x))) → A = Iso.refl U)
    {V : Scheme} (g : V ⟶ Spec (.of K)) {Λ : Type} [Field Λ] [IsSepClosed Λ]
    (y : Spec (.of Λ) ⟶ V)
    (α β : U ≅ V) (hα : α.hom ≫ g = f)
    (hβ : β.hom ≫ g = f)
    (tα : fiber (x ≫ α.hom) ≅ fiber y) (tβ : fiber (x ≫ β.hom) ≅ fiber y)
    (heq : TopologicalAbelianization.map
        ((ContinuousMonoidHom.ofClass (continuousConjAut tα)).comp
          (fundamentalGroupHom α.hom x)) =
      TopologicalAbelianization.map
        ((ContinuousMonoidHom.ofClass (continuousConjAut tβ)).comp
          (fundamentalGroupHom β.hom x))) :
    α = β := by
  let A := α ≪≫ β.symm
  have hβinv : β.inv ≫ f = g := by
    rw [← hβ, ← Category.assoc, β.inv_hom_id, Category.id_comp]
  have hA : A.hom ≫ f = f := by
    change (α.hom ≫ β.inv) ≫ f = _
    rw [Category.assoc, hβinv, hα]
  obtain ⟨s⟩ := nonempty_fiber_iso (y ≫ β.inv) x
  obtain ⟨r⟩ := nonempty_fiber_iso (x ≫ A.hom) x
  let rβ : fiber (x ≫ (β.hom ≫ β.inv)) ≅ fiber x :=
    (eqToIso (congrArg (fun f : U ⟶ U => fiber (x ≫ f)) β.hom_inv_id)) ≪≫
      (eqToIso (congrArg fiber (Category.comp_id x)))
  have hβcomp := fullAbelianMap_comp β.hom β.inv x y x tβ s rβ
  have hid (k : U ⟶ U) (hk : k = 𝟙 U) (r₀ : fiber (x ≫ k) ≅ fiber x) :
      TopologicalAbelianization.map
        ((ContinuousMonoidHom.ofClass (continuousConjAut r₀)).comp
          (fundamentalGroupHom k x)) =
      ContinuousMonoidHom.id (TopologicalAbelianization (π₁ᵉᵗ(x))) := by
    subst k
    exact fullAbelianMap_id x r₀
  have hβid := hid _ β.hom_inv_id rβ
  let bInv := TopologicalAbelianization.map
    ((ContinuousMonoidHom.ofClass (continuousConjAut s)).comp
      (fundamentalGroupHom β.inv y))
  have hAb := (fullAbelianMap_comp α.hom β.inv x y x tα s r).trans
    ((congrArg (fun q => bInv.comp q) heq).trans (hβcomp.symm.trans hβid))
  have hrefl := hFaithful A hA r hAb
  apply Iso.ext
  apply (cancel_mono β.inv).mp
  exact (congrArg Iso.hom hrefl).trans β.hom_inv_id.symm

variable
    {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F)
    {U : Scheme} [IsIntegral U] [CompactSpace U]
    (j : U ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F U.functionField]
    (hfield : algebraMap F U.functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra U.functionField Ω] [Algebra F Ω]
    [IsScalarTower F U.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure U.functionField Ω] [IsSepClosure F Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower K p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]

local notation "xi" => U.genericExtensionMorphism Ω
local notation "G" => Aut (fiber xi)

include hj hfield Q in
/-- Two original open-curve isomorphisms with the same full geometric
abelian action coincide when the source has at least three punctures. -/
theorem openCurveIso_eq_of_fullAbelianAction_eq
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    {V : Scheme} (g : V ⟶ Spec (.of K)) (y : Spec (.of Ω) ⟶ V)
    (α β : U ≅ V) (hα : α.hom ≫ g = j ≫ M.toBase)
    (hβ : β.hom ≫ g = j ≫ M.toBase)
    (tα : fiber (xi ≫ α.hom) ≅ fiber y) (tβ : fiber (xi ≫ β.hom) ≅ fiber y)
    (heq : TopologicalAbelianization.map
        ((ContinuousMonoidHom.ofClass (continuousConjAut tα)).comp
          (fundamentalGroupHom α.hom xi)) =
      TopologicalAbelianization.map
        ((ContinuousMonoidHom.ofClass (continuousConjAut tβ)).comp
          (fundamentalGroupHom β.hom xi))) :
    α = β := by
  exact openCurveIso_eq_of_automorphism_faithful (j ≫ M.toBase) xi
    (openCurveIso_eq_refl_of_fullAbelianAction_eq_id_all_genus M j hj hfield Q hthree)
    g y α β hα hβ tα tβ heq

include hj hfield Q in
/-- The full geometric abelian action determines a linear isomorphism from
an affine hyperbolic curve. This includes one or two omitted places when
the compactification has positive genus. -/
theorem openCurveIso_eq_of_fullAbelianAction_eq_of_affineHyperbolic
    [GeometricallyIntegral M.toBase] [IsScalarTower K F Ω]
    [IsAlgClosure U.functionField Ω] [Nonempty (M.openBoundaryPlaces j)]
    (hHyper : 0 < 2 * (geometricGenus K M.toBase : ℤ) +
      (Nat.card (M.openBoundaryPlaces j) : ℤ) - 2)
    {V : Scheme} (g : V ⟶ Spec (.of K)) (y : Spec (.of Ω) ⟶ V)
    (α β : U ≅ V) (hα : α.hom ≫ g = j ≫ M.toBase)
    (hβ : β.hom ≫ g = j ≫ M.toBase)
    (tα : fiber (xi ≫ α.hom) ≅ fiber y) (tβ : fiber (xi ≫ β.hom) ≅ fiber y)
    (heq : TopologicalAbelianization.map
        ((ContinuousMonoidHom.ofClass (continuousConjAut tα)).comp
          (fundamentalGroupHom α.hom xi)) =
      TopologicalAbelianization.map
        ((ContinuousMonoidHom.ofClass (continuousConjAut tβ)).comp
          (fundamentalGroupHom β.hom xi))) :
    α = β := by
  apply openCurveIso_eq_of_automorphism_faithful (j ≫ M.toBase) xi
    _ g y α β hα hβ tα tβ heq
  by_cases hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j)
  · exact openCurveIso_eq_refl_of_fullAbelianAction_eq_id_all_genus M j hj hfield Q hthree
  · have hg : 0 < geometricGenus K M.toBase := by omega
    exact openCurveIso_eq_refl_of_genus_pos_of_fullAbelianAction_eq_id_of_nonempty_boundary
      M j hj hfield Q hg

end AnabelianGeometry.WeightFiltration
