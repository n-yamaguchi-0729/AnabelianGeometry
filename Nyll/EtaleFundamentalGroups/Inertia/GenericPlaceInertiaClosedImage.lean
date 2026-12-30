/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaCompact
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaImage
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisMapComparison
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertia
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGalois
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Closed images of the original place inertia

The original normalization prime and the original generic geometric point are
retained. Compactness of normalization inertia supplies closedness of its image
under each continuous homomorphism to a Hausdorff group.
-/

@[expose] public section

universe u

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open SchemeTheory CategoryTheory ProCGroups

namespace AnabelianGeometry.WeightFiltration

open EtaleFundamentalGroups.Inertia

attribute [local instance] normalizationCommAlgGaloisAction

/-- The original inertia has closed image under any continuous geometric
quotient to a Hausdorff group, in every characteristic. -/
theorem isClosed_genericPlaceInertia_image
    {k : Type u} [Field k] (U : Scheme.{u}) [IsIntegral U]
    [Algebra k U.functionField]
    {Ω : Type u} [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (v : Place k U.functionField) [Algebra v.toValuationSubring Ω]
    [IsScalarTower v.toValuationSubring U.functionField Ω]
    (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω))
    {A : Type*} [Group A] [TopologicalSpace A] [T2Space A]
    (f : Aut (fiber (U.genericExtensionMorphism Ω)) →ₜ* A) :
    IsClosed ((genericPlaceInertia U v Q).map f.toMonoidHom : Set A) := by
  let m : Gal(Ω/U.functionField) →ₜ* Aut (fiber (U.genericExtensionMorphism Ω)) :=
    fieldSourceAbsoluteGaloisHom U.functionField Ω (U.fromSpecStalk (genericPoint U))
  let I := Q.inertia Gal(Ω/U.functionField)
  have hi : genericPlaceInertia U v Q = (Q.inertia Gal(Ω/U.functionField)).map m.toMonoidHom :=
    (genericPlaceInertia_eq_absoluteInertiaImage U v Q).trans
      (congrArg (fun q => (Q.inertia Gal(Ω/U.functionField)).map q)
        (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U Ω))
  rw [hi]
  have hc := actualNormalizationInertia_isClosed v.toValuationSubring U.functionField Ω Q
  have hclosed : IsClosed (I.map (f.comp m).toMonoidHom : Set A) :=
    (hc.isCompact.image (f.continuous.comp m.continuous)).isClosed
  exact (congrArg (fun B : Subgroup A => IsClosed (B : Set A))
    (Subgroup.map_map I f.toMonoidHom m.toMonoidHom)).mpr hclosed


end AnabelianGeometry.WeightFiltration
