/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedPoint
public import Nyll.AbelianVarieties.Basic
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Fibre

import Mathlib.Topology.Connected.Basic
import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-!
# Geometric integrality of abelian schemes

The identity point is a section of the structure morphism, so a connected
abelian scheme over a field is geometrically connected by Stacks Tag 04KV.
The residue-field criterion then gives geometric integrality over any base ring.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace GoodReductionJacobian

universe u

/-- The residue-field fibre of an abelian scheme has its original relative fibre group law. -/
theorem abelianSchemePropertyBundle_fibreStr
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f) (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    AbelianSchemePropertyBundle (RelativeGroupLaw.baseResidueField s) (RelativeGroupLaw.fibreStr f
      s) := by
  have : Smooth f := hA.smooth
  have : IsProper f := hA.proper
  refine
    { smooth := inferInstanceAs (Smooth (Limits.pullback.snd f
        (RelativeGroupLaw.basePointInclusion s)))
      proper := inferInstanceAs (IsProper (Limits.pullback.snd f
        (RelativeGroupLaw.basePointInclusion s)))
      connectedFibres := ?_
      hasGroupLaw := hA.hasGroupLaw.map fun law => law.fibre s }
  intro point
  have hConnected :=
    (f.fiberHomeo s).connectedSpace_iff.mpr
      (isConnected_iff_connectedSpace.mp (hA.connectedFibres s))
  have hPreimage : (RelativeGroupLaw.fibreStr f s).base ⁻¹' {point} = Set.univ := by
    rw [Set.preimage_singleton]
    exact Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  rw [hPreimage]
  exact connectedSpace_iff_univ.mp hConnected

/-- The structure morphism of an abelian scheme over a field is geometrically integral. -/
theorem AbelianSchemePropertyBundle.geometricallyIntegral
    {k : Type u} [Field k] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}
    (hA : AbelianSchemePropertyBundle k f) : GeometricallyIntegral f := by
  obtain ⟨law⟩ := hA.hasGroupLaw
  let point := law.one (𝟙 (Spec (CommRingCat.of k)))
  have hfibre : f.base ⁻¹' {IsLocalRing.closedPoint k} = Set.univ :=
    Set.eq_univ_of_forall fun x =>
      Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (Subsingleton.elim (f x) _))
  have : ConnectedSpace A :=
    connectedSpace_iff_univ.mpr (hfibre ▸ hA.connectedFibres (IsLocalRing.closedPoint k))
  have : Smooth f := hA.smooth
  have : GeometricallyConnected f :=
    geometricallyConnected_of_connectedSpace_of_section f point.val point.property
  exact Smooth.geometricallyIntegral_of_geometricallyConnected f

/-- An abelian scheme over a field has integral total space. -/
theorem AbelianSchemePropertyBundle.isIntegral_of_field {k : Type u}
  [Field k] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of k)}
    (hJ : AbelianSchemePropertyBundle k f) : IsIntegral J := by
  let : GeometricallyIntegral f := hJ.geometricallyIntegral
  exact GeometricallyIntegral.isIntegral_of_subsingleton f

/-- The structure morphism of an abelian scheme over a commutative ring
is geometrically integral. -/
theorem AbelianSchemePropertyBundle.geometricallyIntegral_of_commRing
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f) : GeometricallyIntegral f := by
  rw [GeometricallyIntegral.iff_geometricallyIntegral_fiber]
  intro s
  exact (abelianSchemePropertyBundle_fibreStr hA s).geometricallyIntegral

/-- The structure morphism of an abelian scheme is geometrically connected. -/
theorem AbelianSchemePropertyBundle.geometricallyConnected_of_commRing
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f) : GeometricallyConnected f := by
  have : GeometricallyIntegral f := hA.geometricallyIntegral_of_commRing
  exact geometricallyConnected_of_geometricallyIrreducible f

/-- An abelian scheme with a specified relative group law
is geometrically connected over its base. -/
theorem AbelianSchemePropertyBundle.geometricallyConnected_of_groupLaw
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (.of R)}
    (hA : AbelianSchemePropertyBundle R f) (L : RelativeGroupLaw R f) :
    GeometricallyConnected f :=
  ({ hA with hasGroupLaw :=
    ⟨L⟩ } : AbelianSchemePropertyBundle R f).geometricallyConnected_of_commRing

end GoodReductionJacobian
