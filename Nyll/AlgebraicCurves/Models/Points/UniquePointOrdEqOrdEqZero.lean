/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorFpqcGluing
public import Nyll.AlgebraicCurves.Models.Construction.Basic
import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
import Nyll.AlgebraicCurves.Models.Ramification.Ramification
import Nyll.AlgebraicCurves.Places.NormTrace.OrdNormEqSumFiberOverSeparable
import Nyll.SchemeTheory.Morphisms.ClosedImmersionLift

/-! # Orders of functions after extending an algebraically closed base

The graph of a rational point remains a section and its defining ideal
pulls back to the defining ideal of the new section. Thus its parameter
retains order one. Points outside these sections lie over the generic point.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

namespace AlgebraicCurve.CurveModel

private theorem preservesOrder
    {κ k E F : Type*} [Field κ] [Field k] [Field E] [Field F] [Algebra κ E] [Algebra k F]
    (a : Place κ E) (b : Place k F) (ψ : E →+* F)
    (j : a.toValuationSubring →+* b.toValuationSubring)
    (square : ∀ r, (j r : F) = ψ (r : E))
    (maximal : (IsLocalRing.maximalIdeal a.toValuationSubring).map j =
      IsLocalRing.maximalIdeal b.toValuationSubring) :
    ∀ f, b.ord (ψ f) = a.ord f := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible a.toValuationSubring
  have parameter : Ideal.span {j t} = IsLocalRing.maximalIdeal b.toValuationSubring ^ 1 := by
    rw [pow_one, ← maximal, ht.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have order : b.ord (ψ (t : E)) = 1 := by
    rw [← square, b.ord_coe_eq_of_span_singleton_eq_pow_maximalIdeal parameter, Nat.cast_one]
  intro f
  rcases eq_or_ne f 0 with rfl | hf
  · rw [map_zero, a.ord_zero, b.ord_zero]
  obtain ⟨unit, decomp⟩ := a.exists_unit_mul_zpow hf ht
  have mapped : b.ord (ψ ((unit : a.toValuationSubring) : E)) = 0 := by
    rw [← square]
    exact b.ord_coe_unit (Units.map j.toMonoidHom unit)
  have hu : ψ ((unit : a.toValuationSubring) : E) ≠ 0 :=
    (map_ne_zero_iff ψ ψ.injective).mpr fun h => unit.ne_zero (Subtype.ext h)
  have nz : ψ (t : E) ≠ 0 :=
    (map_ne_zero_iff ψ ψ.injective).mpr fun h => ht.ne_zero (Subtype.ext h)
  conv_lhs => rw [decomp, map_mul, map_zpow₀]
  rw [b.ord_mul hu (zpow_ne_zero _ nz), mapped, b.ord_zpow, order, zero_add, mul_one]

private theorem closedFibreOrder
    {κ : Type u} [Field κ] {k : Type u} [Field k]
    {E : Type v} [Field E] [Algebra κ E] {F : Type w} [Field F] [Algebra k F]
    (A : CurveModel κ E) (B : CurveModel k F) (g : B.C ⟶ A.C)
    (ψ : E →+* F) (y : closedPoints B.C) (closed : IsClosed ({g y.val} : Set A.C))
    (square : ∀ s : A.C.presheaf.stalk (g y.val),
      B.ffEquiv.symm (algebraMap _ B.C.functionField (g.stalkMap y.val s)) =
        ψ (A.ffEquiv.symm (algebraMap _ A.C.functionField s)))
    (maximal : (IsLocalRing.maximalIdeal (A.C.presheaf.stalk (g y.val))).map
        (g.stalkMap y.val).hom = IsLocalRing.maximalIdeal (B.C.presheaf.stalk y.val)) :
    ∀ f, (B.placeOfPoint y).ord (ψ f) = (A.placeOfPoint ⟨g y.val, closed⟩).ord f := by
  let x : closedPoints A.C := ⟨g y.val, closed⟩
  let a := A.stalkValuationEquiv x
  let b := B.stalkValuationEquiv y
  let j := b.toRingHom.comp ((g.stalkMap y.val).hom.comp a.symm.toRingHom)
  apply preservesOrder (A.placeOfPoint x) (B.placeOfPoint y) ψ j
  · intro r
    refine (square (a.symm r)).trans ?_
    exact congrArg ψ (congrArg Subtype.val (a.apply_symm_apply r))
  · have left : (IsLocalRing.maximalIdeal (A.placeOfPoint x).toValuationSubring).map
        a.symm.toRingHom = IsLocalRing.maximalIdeal (A.C.presheaf.stalk (g y.val)) :=
      IsLocalRing.map_ringEquiv_maximalIdeal a.symm
    unfold j
    rw [← Ideal.map_map, ← Ideal.map_map, left, maximal]
    exact B.stalkValuationEquiv_map_maximalIdeal y

theorem
existsUnique_point_and_ord_eq_and_ord_eq_zero_of_iso_pullback_of_ffEquiv_symm_germToFunctionField_eq
    {κ : Type u} [Field κ] [IsAlgClosed κ] {k : Type u} [Field k] [IsAlgClosed k] (φ : κ →+* k)
    {F₀ : Type v} [Field F₀] [Algebra κ F₀] {F : Type w} [Field F] [Algebra k F]
    (M₀ : CurveModel κ F₀) (M : CurveModel k F)
    (e : M.C ≅ pullback M₀.toBase (Spec.map (CommRingCat.ofHom φ)))
    (he : e.hom ≫ pullback.snd M₀.toBase (Spec.map (CommRingCat.ofHom φ)) = M.toBase)
    (ψ : F₀ →+* F)
    (hsq : ∀ (U : M₀.C.Opens) [Nonempty (Scheme.Opens.toScheme U)]
        [Nonempty (Scheme.Opens.toScheme ((e.hom ≫ pullback.fst M₀.toBase (Spec.map
          (CommRingCat.ofHom φ))) ⁻¹ᵁ U))] (s : Γ(M₀.C, U)),
      M.ffEquiv.symm (M.C.germToFunctionField ((e.hom ≫ pullback.fst M₀.toBase (Spec.map
        (CommRingCat.ofHom φ))) ⁻¹ᵁ U) (((e.hom ≫ pullback.fst M₀.toBase (Spec.map
        (CommRingCat.ofHom φ))).app U).hom s)) =
        ψ (M₀.ffEquiv.symm (M₀.C.germToFunctionField U s))) :
    (∀ y₀ : {q : Spec (CommRingCat.of κ) ⟶ M₀.C // q ≫ M₀.toBase = 𝟙 _}, ∃! y : {q : Spec
      (CommRingCat.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _},
      y.val ≫ (e.hom ≫ pullback.fst M₀.toBase (Spec.map (CommRingCat.ofHom φ))) = Spec.map
        (CommRingCat.ofHom φ) ≫ y₀.val) ∧
    (∀ (y₀ : {q : Spec (CommRingCat.of κ) ⟶ M₀.C // q ≫ M₀.toBase = 𝟙 _}) (y : {q : Spec
      (CommRingCat.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _}),
      y.val ≫ (e.hom ≫ pullback.fst M₀.toBase (Spec.map (CommRingCat.ofHom φ))) = Spec.map
        (CommRingCat.ofHom φ) ≫ y₀.val →
      (M.pointEquivPlace y).toValuationSubring.comap ψ = (M₀.pointEquivPlace y₀).toValuationSubring
        ∧
        ∀ f : F₀, (M.pointEquivPlace y).ord (ψ f) = (M₀.pointEquivPlace y₀).ord f) ∧
    (∀ Q : Place k F,
      (∀ (y₀ : {q : Spec (CommRingCat.of κ) ⟶ M₀.C // q ≫ M₀.toBase = 𝟙 _}) (y : {q : Spec
        (CommRingCat.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _}),
        y.val ≫ (e.hom ≫ pullback.fst M₀.toBase (Spec.map (CommRingCat.ofHom φ))) = Spec.map
          (CommRingCat.ofHom φ) ≫ y₀.val → Q ≠ M.pointEquivPlace y) →
      ∀ f : F₀, f ≠ 0 → Q.ord (ψ f) = 0) := by
  let t := Spec.map (CommRingCat.ofHom φ)
  let g := e.hom ≫ pullback.fst M₀.toBase t
  have cart : IsPullback g M.toBase M₀.toBase t := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ e rfl he
    unfold g
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
  have square (z : M.C) (a : M₀.C.presheaf.stalk (g z)) :
      M.ffEquiv.symm (algebraMap _ M.C.functionField (g.stalkMap z a)) =
        ψ (M₀.ffEquiv.symm (algebraMap _ M₀.C.functionField a)) := by
    obtain ⟨U, hz, s, rfl⟩ := M₀.C.presheaf.exists_germ_eq a
    have : Nonempty U := ⟨⟨_, hz⟩⟩
    have : Nonempty (g ⁻¹ᵁ U) := ⟨⟨z, hz⟩⟩
    rw [g.germ_stalkMap_apply U z hz s, M₀.C.algebraMap_germ_eq_germToFunctionField hz,
      M.C.algebraMap_germ_eq_germToFunctionField (show z ∈ g ⁻¹ᵁ U from hz)]
    exact hsq U s
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have eq : (t ≫ x.val) ≫ M₀.toBase = 𝟙 _ ≫ t := by
      rw [Category.assoc, x.property, Category.comp_id, Category.id_comp]
    let y := cart.lift (t ≫ x.val) (𝟙 _) eq
    have fy : y ≫ g = t ≫ x.val := cart.lift_fst _ _ _
    have by' : y ≫ M.toBase = 𝟙 _ := cart.lift_snd _ _ _
    refine ⟨⟨y, by'⟩, fy, ?_⟩
    intro z hz
    apply Subtype.ext
    change z.val = y
    apply (cancel_mono e.hom).mp
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      exact hz.trans fy.symm
    · rw [Category.assoc, Category.assoc, he, z.property, by']
  · intro x y hOver
    have : IsClosedImmersion (x.val ≫ M₀.toBase) := by rw [x.property]; infer_instance
    have : IsClosedImmersion x.val := .of_comp x.val M₀.toBase
    have sectionSquare : IsPullback y.val t g x.val := by
      refine (IsPullback.of_bot ?_ hOver.symm cart).flip
      rw [y.property, x.property]
      exact IsPullback.id_vert t
    have ker := Stacks.Hilbert.ker_of_isPullback sectionSquare
    let z := pointEquivClosedPoint M.toBase y
    let p := pointEquivClosedPoint M₀.toBase x
    have eq : g z.val = p.val := by
      have applied := congrArg (fun f : Spec (.of k) ⟶ M₀.C =>
        f (IsLocalRing.closedPoint k)) hOver
      change g z.val = x.val (t (IsLocalRing.closedPoint k)) at applied
      rw [Subsingleton.elim (t (IsLocalRing.closedPoint k)) (IsLocalRing.closedPoint κ)] at applied
      exact applied
    have closed : IsClosed ({g z.val} : Set M₀.C) := eq.symm ▸ p.property
    have source : x.val.ker.stalkIdeal (g z.val) =
        IsLocalRing.maximalIdeal (M₀.C.presheaf.stalk (g z.val)) := by
      rw [eq]
      exact (M₀.kernelStalk x).1
    have maximal : (IsLocalRing.maximalIdeal (M₀.C.presheaf.stalk (g z.val))).map
        (g.stalkMap z.val).hom = IsLocalRing.maximalIdeal (M.C.presheaf.stalk z.val) := by
      rw [← source, ← Scheme.IdealSheafData.stalkIdeal_comap, ← ker]
      exact (M.kernelStalk y).1
    have centre : (⟨g z.val, closed⟩ : closedPoints M₀.C) = p := Subtype.ext eq
    have order := closedFibreOrder M₀ M g ψ z closed (square z.val) maximal
    rw [centre] at order
    refine ⟨ValuationSubring.ext _ _ fun f => ?_, order⟩
    change ψ f ∈ (M.placeOfPoint z).toValuationSubring ↔ f ∈ (M₀.placeOfPoint p).toValuationSubring
    rw [Place.integral_iff_order, Place.integral_iff_order, order]
  · intro Q outside f _
    obtain ⟨y, rfl⟩ := M.pointEquivPlace.surjective Q
    let z := pointEquivClosedPoint M.toBase y
    have gen : g z.val = genericPoint M₀.C := by
      by_contra ne
      have closed := isClosed_singleton_of_ne_genericPoint M₀.toBase (g z.val) ne
      let x := pointOfClosedPoint M₀.toBase (g z.val) closed
      have hx : x ≫ M₀.toBase = 𝟙 _ := pointOfClosedPoint_comp _ _ _
      have : IsClosedImmersion (x ≫ M₀.toBase) := by rw [hx]; infer_instance
      have : IsClosedImmersion x := .of_comp x M₀.toBase
      have subset : Set.range (y.val ≫ g) ⊆ Set.range x := by
        rintro _ ⟨b, rfl⟩
        rw [Subsingleton.elim b (IsLocalRing.closedPoint k)]
        exact ⟨IsLocalRing.closedPoint κ, pointOfClosedPoint_apply _ _ _ _⟩
      obtain ⟨u, hu⟩ :=
        IsClosedImmersion.exists_lift_of_isReduced_of_range_subset x (y.val ≫ g) subset
      have eq : u = t := by
        calc
          u = (u ≫ x) ≫ M₀.toBase := by rw [Category.assoc, hx, Category.comp_id]
          _ = t := by
            rw [hu, Category.assoc, cart.w, ← Category.assoc, y.property, Category.id_comp]
      exact outside ⟨x, hx⟩ y (hu.symm.trans (congrArg (· ≫ x) eq)) rfl
    have all (a : F₀) : ψ a ∈ (M.placeOfPoint z).toValuationSubring := by
      have mem : M₀.ffEquiv a ∈
          (algebraMap (M₀.C.presheaf.stalk (g z.val)) M₀.C.functionField).range := by
        rw [gen]
        refine ⟨M₀.ffEquiv a, ?_⟩
        change (M₀.C.presheaf.stalkSpecializes (specializes_refl _)) (M₀.ffEquiv a) = _
        rw [TopCat.Presheaf.stalkSpecializes_refl]
        rfl
      obtain ⟨b, hb⟩ := mem
      have val := square z.val b
      rw [hb, M₀.ffEquiv.symm_apply_apply] at val
      rw [← val]
      exact (M.stalkValuationEquiv z (g.stalkMap z.val b)).property
    exact (M.placeOfPoint z).ord_eq_zero_of_mem_of_inv_mem (all f) (by
      rw [← map_inv₀]
      exact all _)

end AlgebraicCurve.CurveModel
