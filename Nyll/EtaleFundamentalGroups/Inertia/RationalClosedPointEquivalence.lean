/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointResidueDecomposition
public import Nyll.AlgebraicCurves.Places.ValuationRings.IsRationalRangeStalkSectionEq
public import Nyll.SchemeTheory.LocalGeometry.RationalSectionFieldPoints
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointRayInertia
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Actual rational points and degree-one original closed-point places

The existing residue-point morphism has the original closed-point center.
At residue degree one the canonical scalar map is an isomorphism, so its
inverse gives the original rational point at that center. Conversely, the
existing stalk-range theorem makes the place of a rational section rational.
The existing field-point uniqueness theorem gives uniqueness and the exact
bijection, over an arbitrary base field.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve

namespace EtaleFundamentalGroups.Inertia

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]

/-- The existing valuation-residue point has the same actual closed-point
center as the stalk from which it was constructed. -/
theorem closedPointPlaceResiduePoint_apply (x : closedPoints X) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    ∀ a : Spec (.of (closedPointPlace c x).ResidueField),
      closedPointPlaceResiduePoint c x a = x.val := by
  intro baseAlgebra a
  rw [closedPointPlaceResiduePoint_eq_fromSpecResidueField]
  exact X.fromSpecResidueField_apply x.val _

/-- An original closed-point place has degree one precisely when its
center is the center of a unique actual rational section. -/
theorem closedPointPlace_deg_eq_one_iff_exists_unique_rationalPoint (x : closedPoints X) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    (closedPointPlace c x).deg = 1 ↔
      ∃! p : Spec (.of k) ⟶ X,
        p ≫ c = 𝟙 _ ∧ p (IsLocalRing.closedPoint k) = x.val := by
  intro baseAlgebra
  constructor
  · intro hx
    let v := closedPointPlace c x
    have hscalar : Function.Bijective (algebraMap k v.ResidueField) :=
      Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hx
    let e : k ≃+* v.ResidueField := RingEquiv.ofBijective (algebraMap k v.ResidueField) hscalar
    let p : Spec (.of k) ⟶ X := Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
      closedPointPlaceResiduePoint c x
    have hp : p ≫ c = 𝟙 _ := by
      change (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
        closedPointPlaceResiduePoint c x) ≫ c = _
      rw [Category.assoc, closedPointPlaceResiduePoint_comp_base, ← Spec.map_comp]
      have he : CommRingCat.ofHom (algebraMap k v.ResidueField) ≫
          CommRingCat.ofHom e.symm.toRingHom = 𝟙 (CommRingCat.of k) := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro a
        exact e.symm_apply_apply a
      rw [he, Spec.map_id]
    have hcenter : p (IsLocalRing.closedPoint k) = x.val :=
      closedPointPlaceResiduePoint_apply c x _
    refine ⟨p, ⟨hp, hcenter⟩, ?_⟩
    intro q hq
    have h := Scheme.fieldPoint_eq_comp_rationalSection_of_center_eq c p hp (𝟙 _) q hq.1
      (hq.2.trans hcenter.symm)
    simpa only [Category.id_comp] using h
  · rintro ⟨p, hp, _⟩
    apply (Place.isRational_iff_deg_eq_one (closedPointPlace c x)).mp
    apply Place.isRational_of_range_stalk_section_eq c p hp.1 (closedPointPlace c x)
    have hcenter : p.base (IsLocalRing.closedPoint k) = x.val := hp.2
    have htransport := congrArg
      (fun a : X => (algebraMap (X.presheaf.stalk a) X.functionField).range =
        (closedPointPlace c x).toValuationSubring.toSubring) hcenter
    exact Eq.mpr htransport (closedPointPlace_range c x)

/-- Rational sections of the original smooth curve are identified with
its actual degree-one closed-point places, without an algebraically closed
base assumption or a replacement curve model. -/
noncomputable def rationalPointEquivDegreeOneClosedPoint :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    {p : Spec (.of k) ⟶ X // p ≫ c = 𝟙 _} ≃
      {x : closedPoints X // (closedPointPlace c x).deg = 1} := by
  intro baseAlgebra
  let f : {p : Spec (.of k) ⟶ X // p ≫ c = 𝟙 _} →
      {x : closedPoints X // (closedPointPlace c x).deg = 1} := fun p => by
    have : IsClosedImmersion p.val := isClosedImmersion_of_comp_eq_id c p.val p.property
    have hclosed : IsClosed ({p.val (IsLocalRing.closedPoint k)} : Set X) := by
      have h := p.val.isClosedEmbedding.isClosed_range
      have hrange : Set.range p.val = {p.val (IsLocalRing.closedPoint k)} :=
        Set.range_eq_singleton (fun a => congrArg p.val (Subsingleton.elim a _))
      rw [hrange] at h
      exact h
    let x : closedPoints X := ⟨p.val (IsLocalRing.closedPoint k),
      mem_closedPoints_iff.mpr hclosed⟩
    refine ⟨x, (Place.isRational_iff_deg_eq_one (closedPointPlace c x)).mp ?_⟩
    exact Place.isRational_of_range_stalk_section_eq c p.val p.property
      (closedPointPlace c x) (closedPointPlace_range c x)
  apply Equiv.ofBijective f
  constructor
  · intro p q hpq
    apply Subtype.ext
    have hcenter : p.val (IsLocalRing.closedPoint k) = q.val (IsLocalRing.closedPoint k) :=
      congrArg (fun z : {x : closedPoints X // (closedPointPlace c x).deg = 1} => z.val.val) hpq
    have h := Scheme.fieldPoint_eq_comp_rationalSection_of_center_eq c q.val q.property
      (𝟙 _) p.val p.property hcenter
    simpa only [Category.id_comp] using h
  · intro x
    obtain ⟨p, hp, _⟩ :=
      (closedPointPlace_deg_eq_one_iff_exists_unique_rationalPoint c x.val).mp x.property
    refine ⟨⟨p, hp.1⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hp.2

/-- The equivalence preserves the literal image of the unique point of
`Spec k`; no separately chosen closed-point correspondence is used. -/
theorem rationalPointEquivDegreeOneClosedPoint_apply_val
    (p : {p : Spec (.of k) ⟶ X // p ≫ c = 𝟙 _}) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    (rationalPointEquivDegreeOneClosedPoint c p).val.val = p.val (IsLocalRing.closedPoint k) := by
  intro baseAlgebra
  rfl


section InteriorPlaces

variable {U : Scheme.{u}} [IsIntegral U] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] smoothOpenCurve

/-- The original rational points are exactly the degree-one places outside
its actual compactification boundary, with their original stalk valuations. -/
noncomputable def rationalPointEquivDegreeOneInteriorPlace :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    {P : Spec (.of k) ⟶ U // P ≫ (j ≫ c) = 𝟙 _} ≃
      {v : Place k U.functionField // openSourceBoundaryModulus c j v = 0 ∧ v.deg = 1} := by
  intro baseAlgebra
  let e := rationalPointEquivDegreeOneClosedPoint (j ≫ c)
  let f : {P : Spec (.of k) ⟶ U // P ≫ (j ≫ c) = 𝟙 _} →
      {v : Place k U.functionField // openSourceBoundaryModulus c j v = 0 ∧ v.deg = 1} :=
    fun P => ⟨closedPointPlace (j ≫ c) (e P).val,
      ⟨(openSourceBoundaryModulus_eq_zero_iff c j _).mpr
        (closedPointPlace_not_mem_openSourceBoundary c j (e P).val), (e P).property⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro P Q h
    apply e.injective
    apply Subtype.ext
    apply closedPointPlace_injective (j ≫ c)
    exact congrArg Subtype.val h
  · intro v
    obtain ⟨x, hx⟩ := exists_closedPointPlace_of_not_mem_openSourceBoundary c j v.val
      ((openSourceBoundaryModulus_eq_zero_iff c j v.val).mp v.property.1)
    have hxdegree : (closedPointPlace (j ≫ c) x).deg = 1 := by
      rw [hx]
      exact v.property.2
    let y : {x : closedPoints U // (closedPointPlace (j ≫ c) x).deg = 1} := ⟨x, hxdegree⟩
    refine ⟨e.symm y, ?_⟩
    apply Subtype.ext
    change closedPointPlace (j ≫ c) (e (e.symm y)).val = v.val
    rw [e.apply_symm_apply]
    exact hx

/-- The interior-place correspondence uses the same actual degree-one
closed center and the same original valuation ring. -/
theorem rationalPointEquivDegreeOneInteriorPlace_apply_val
    (P : {P : Spec (.of k) ⟶ U // P ≫ (j ≫ c) = 𝟙 _}) :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    (rationalPointEquivDegreeOneInteriorPlace c j P).val =
      closedPointPlace (j ≫ c) (rationalPointEquivDegreeOneClosedPoint (j ≫ c) P).val := by
  intro baseAlgebra
  rfl

end InteriorPlaces

end EtaleFundamentalGroups.Inertia
