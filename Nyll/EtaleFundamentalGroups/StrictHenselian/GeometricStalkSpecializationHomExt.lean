/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalk
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkNeighborhoodLift
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkResidue
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkStructure
public import Nyll.SchemeTheory.Etale.HenselianLocalSection
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkFlat
import StacksFrontier.RingTheory.Henselian.UnramifiedAlgHomExt

/-!
# Rigidity of maps from a geometric stalk

An element of the stalk is represented in an étale algebra over the base.
Stacks Tag 04GK gives uniqueness there modulo the Jacobson radical. In a
local target this includes the kernel of any map to a field.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace EtaleFundamentalGroups.StrictHenselian

universe u

/-- Maps from a pointed étale colimit to a local ring agree if they coincide
on the base and after composition with a field-valued point of the target. -/
theorem geometricStalk_ringHom_ext_of_structure_residue
    {R S Ω Ψ : Type u} [CommRing R] [CommRing S] [IsLocalRing S]
    [Field Ω] [Field Ψ] (φ : R →+* Ω) (r : S →+* Ψ)
    (F G : geometricStalk (Spec.map (CommRingCat.ofHom φ)) →+* S)
    (hbase : F.comp (geometricStalkStructureMap φ) = G.comp (geometricStalkStructureMap φ))
    (hpoint : r.comp F = r.comp G) : F = G := by
  let : Algebra R S := (F.comp (geometricStalkStructureMap φ)).toAlgebra
  have hker : RingHom.ker r ≤ Ideal.jacobson (⊥ : Ideal S) :=
    (le_maximalIdeal (RingHom.ker_ne_top r)).trans
      (jacobson_eq_maximalIdeal (⊥ : Ideal S) bot_ne_top).symm.le
  apply RingHom.ext
  intro a
  let : Algebra R (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
    (geometricStalkStructureMap φ).toAlgebra
  obtain ⟨B, _, _, _, γ, y, hy⟩ := geometricStalk_exists_etale_algebra_representative φ a
  let f : B →ₐ[R] S :=
    { __ := F.comp γ.toRingHom
      commutes' x := congrArg F (γ.commutes x) }
  let g : B →ₐ[R] S :=
    { __ := G.comp γ.toRingHom
      commutes' x := (congrArg G (γ.commutes x)).trans (RingHom.congr_fun hbase.symm x) }
  have h : f = g := by
    apply Stacks.Henselian.FiniteEtaleEquivalence.algHom_ext_of_le_jacobson R hker
    intro b
    apply Ideal.Quotient.eq.mpr
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact RingHom.congr_fun hpoint (γ b)
  rw [← hy]
  exact AlgHom.congr_fun h y

/-- Structure and evaluation determine a map even when the target stalk
belongs to a different base scheme. -/
theorem geometricStalk_hom_ext_of_structure_evaluation
    {R Ω Ψ : Type u} [CommRing R] [Field Ω]
    [Field Ψ] {T : Scheme.{u}}
    (s : R →+* Ω) (t : Spec (.of Ψ) ⟶ T)
    (F G : geometricStalk (Spec.map (CommRingCat.ofHom s)) ⟶ geometricStalk t)
    (hbase : F.hom.comp (geometricStalkStructureMap s) =
      G.hom.comp (geometricStalkStructureMap s))
    (hevaluation : F ≫ geometricStalkEvaluation t = G ≫ geometricStalkEvaluation t) :
    F = G := by
  apply CommRingCat.hom_ext
  exact geometricStalk_ringHom_ext_of_structure_residue s
    (geometricStalkEvaluation t).hom F.hom G.hom hbase (congrArg CommRingCat.Hom.hom hevaluation)

end EtaleFundamentalGroups.StrictHenselian
