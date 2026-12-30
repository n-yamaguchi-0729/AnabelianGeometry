/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.SmoothSectionLifting
public import Nyll.SchemeTheory.LocalGeometry.Points
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Topology.JacobsonSpace

/-! # A Jacobian mark over a strictly Henselian base -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace AnabelianGeometry.GeometricFundamentalGroup

universe u

/-- A smooth proper curve with geometrically connected fibres over a strictly
Henselian local ring has a section whose image is finite étale over the base. -/
theorem exists_finiteEtale_auxiliaryMark_of_smoothProper
    (R : Type u) [CommRing R] [HenselianLocalRing R] [IsAlgClosed (ResidueField R)]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) [IsProper c] [Smooth c]
    [GeometricallyConnected c] :
    ∃ B : C.IdealSheafData, Nonempty B.subscheme ∧ IsFiniteEtale (B.subschemeι ≫ c) := by
  let k := ResidueField R
  let s := Spec.map (CommRingCat.ofHom (residue R))
  let C₀ := pullback c s
  let c₀ : C₀ ⟶ Spec (.of k) := pullback.snd c s
  let : ConnectedSpace C₀ := GeometricallyConnected.connectedSpace_of_subsingleton c₀
  let : IsProper c₀ := inferInstanceAs (IsProper (pullback.snd c s))
  let : JacobsonSpace C₀ := LocallyOfFiniteType.jacobsonSpace c₀
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty : (Set.univ : Set C₀).Nonempty) isClosed_univ.isLocallyClosed
  obtain ⟨y₀, hy₀, _⟩ :=
    C₀.exists_SpecMap_comp_eq_of_isAlgClosed_of_isClosed_singleton c₀ k y hy
  have hpoint : (y₀ ≫ pullback.fst c s) ≫ c = s := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hy₀]
    simp only [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  obtain ⟨ε, hε, _⟩ :=
    Smooth.exists_comp_eq_id_and_specMap_comp_eq_of_henselianLocalRing
      c (y₀ ≫ pullback.fst c s) hpoint
  have : IsClosedImmersion (ε ≫ c) := by rw [hε]; infer_instance
  let : IsClosedImmersion ε := IsClosedImmersion.of_comp ε c
  have hcomp : ε.toImage ≫ (ε.ker.subschemeι ≫ c) = 𝟙 _ := by
    rw [← Category.assoc, ε.toImage_imageι, hε]
  have : IsIso (ε.toImage ≫ (ε.ker.subschemeι ≫ c)) := by
    rw [hcomp]
    infer_instance
  let : IsIso (ε.ker.subschemeι ≫ c) := IsIso.of_isIso_comp_left ε.toImage _
  exact ⟨ε.ker, ⟨ε.toImage (closedPoint R)⟩, ⟨⟩⟩

end AnabelianGeometry.GeometricFundamentalGroup
