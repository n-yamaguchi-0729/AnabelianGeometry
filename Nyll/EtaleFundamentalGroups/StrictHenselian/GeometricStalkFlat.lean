/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkStructure
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkAlgebraColimit
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.RingTheory.RingHom.Etale
public import StacksFrontier.RingTheory.Henselian.Henselization.Defs
public import StacksFrontier.RingTheory.Etale.FilteredColimit.Basic
import StacksFrontier.Algebra.Category.Ring.FinitePresentation
import StacksFrontier.RingTheory.Etale.IndEtaleUniverseSupplement
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Flat


/-!
# Ind-étaleness of the geometric stalk

A finitely presented algebra mapping into the stalk factors through a
pointed neighborhood. Refining that neighborhood by an affine open gives
the étale factorization of Stacks Tag 07C3. This works for any point field.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace EtaleFundamentalGroups.StrictHenselian

universe u

/-- Every actual pointed étale neighborhood has an affine pointed étale
refinement, constructed by lifting the geometric point to an affine open. -/
theorem geometricStalk_exists_affine_refinement
    {S : Scheme.{u}} {Ω : Type u} [Field Ω]
    (s : Spec (.of Ω) ⟶ S) (W : S.Etale)
    (t : (Scheme.pointEtaleNeighborhoods s).fiber.obj W) :
    ∃ (V : S.Etale) (v : (Scheme.pointEtaleNeighborhoods s).fiber.obj V) (f : V ⟶ W),
      IsAffine V.left ∧ (Scheme.pointEtaleNeighborhoods s).fiber.map f v = t := by
  let tHom : Spec (CommRingCat.of Ω) ⟶ W.left := t.left
  let p : W.left ⟶ S := W.hom
  obtain ⟨A, j, hj, hmem, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := tHom default) (U := ⊤) (by trivial)
  let : IsOpenImmersion j := hj
  have hrange : Set.range tHom ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x default]
    exact hmem
  let l : Spec (CommRingCat.of Ω) ⟶ Spec A := IsOpenImmersion.lift j tHom hrange
  have hl : l ≫ j = tHom := IsOpenImmersion.lift_fac j tHom hrange
  have hjp : Etale (j ≫ p) := by
    let : Etale p := W.prop
    exact Etale.etale_comp j p
  let V : S.Etale := MorphismProperty.Over.mk ⊤ (j ≫ p) hjp
  have hlp : l ≫ (j ≫ p) = s := by
    rw [← Category.assoc, hl]
    exact Over.w t
  let v : (Scheme.pointEtaleNeighborhoods s).fiber.obj V := by
    change Over.mk s ⟶ Over.mk (j ≫ p)
    exact Over.homMk l hlp
  let f : V ⟶ W := MorphismProperty.Over.homMk (show V.left ⟶ W.left from j) rfl
  have hV : IsAffine V.left := by
    change IsAffine (Spec A)
    infer_instance
  refine ⟨V, v, f, hV, ?_⟩
  apply Over.OverMorphism.ext
  exact hl

/-- The literal coefficient map on an affine étale neighborhood is étale. -/
theorem geometricNeighborhood_structureMap_etale
    {R : Type u} [CommRing R] (V : (Spec (CommRingCat.of R)).Etale)
    [IsAffine V.left] :
    (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.hom.appTop).hom).Etale := by
  change (V.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).Etale
  apply RingHom.Etale.stableUnderComposition
  · exact RingHom.Etale.of_bijective
      ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (CommRingCat.of R)).inv).mp
        inferInstance)
  · exact HasRingHomProperty.appTop (P := @Etale)
      (show V.left ⟶ Spec (CommRingCat.of R) from V.hom) inferInstance

variable {R Ω : Type u} [CommRing R] [Field Ω]
  (φ : R →+* Ω)

/-- The actual algebra of germs is an ind-étale algebra of the base. -/
theorem geometricStalk_ind_etale :
    let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
    (CommAlgCat.etale.{u} R).ind.{u} (CommAlgCat.of R H) := by
  intro H structureAlgebra
  rw [CommAlgCat.ind_etale_iff_ind_algebraMap, MorphismProperty.ind_iff_ind_underMk]
  rw [CommRingCat.ind_under_iff_exists_factorization _
    (fun (C : Under (CommRingCat.of R)) (h : CommRingCat.etale.underObj C) =>
      (RingHom.Etale.iff_flat_and_formallyUnramified.mp h).2.2)]
  intro A hA f
  have : IsFinitelyPresentable.{u} A := CommRingCat.isFinitelyPresentable_under _ A hA
  obtain ⟨i, g, hg⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (geometricStalkSmallAlgebraCoconeIsColimit φ) f
  let s := Spec.map (CommRingCat.ofHom φ)
  let P := Scheme.pointEtaleNeighborhoods s
  let j := (FinallySmall.fromFilteredFinalModel P.fiber.Elementsᵒᵖ).obj i
  obtain ⟨V, v, t, aff, ht⟩ := geometricStalk_exists_affine_refinement s j.unop.obj j.unop.val
  have : IsAffine V.left := aff
  let k := op (P.fiber.elementsMk V v)
  let a : k.unop ⟶ j.unop := Functor.Elements.homMk t ht
  let u : j ⟶ k := a.op
  let D := geometricStalkAlgebraDiagram φ
  let c := geometricStalkAlgebraCocone φ
  refine ⟨D.obj k, g ≫ D.map u, c.ι.app k, ?_, geometricNeighborhood_structureMap_etale V⟩
  erw [Category.assoc, c.w u]
  exact hg

/-- A germ over an affine base comes from an étale algebra over the base ring. -/
theorem geometricStalk_exists_etale_algebra_representative
    (a : geometricStalk (Spec.map (CommRingCat.ofHom φ))) :
    let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (γ : S →ₐ[R] H) (y : S), γ y = a := by
  intro H actualStructureAlgebra
  have h : StacksDraft.IndEtale R H :=
    StacksDraft.indEtale_iff.mpr (geometricStalk_ind_etale φ)
  obtain ⟨E, _, _, hE, g, γ, he⟩ :=
    h.exists_etale_factorization (Polynomial R) (Polynomial.aeval a)
  refine ⟨E, inferInstance, inferInstance, hE, γ, g Polynomial.X, ?_⟩
  exact (AlgHom.congr_fun he Polynomial.X).trans (Polynomial.aeval_X a)

/-- Flatness follows from the étale factorization criterion. -/
theorem geometricStalkStructureMap_flat : (geometricStalkStructureMap φ).Flat := by
  let : Algebra R (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
    (geometricStalkStructureMap φ).toAlgebra
  exact CommAlgCat.flat_of_ind_etale (geometricStalk_ind_etale φ)

/-- At a closed geometric point of a local base, the constructed structure map
is faithfully flat. -/
theorem geometricStalkStructureMap_faithfullyFlat [IsLocalRing R] [IsLocalHom φ] :
    (geometricStalkStructureMap φ).FaithfullyFlat := by
  let : Algebra R (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
    (geometricStalkStructureMap φ).toAlgebra
  let : Module.Flat R (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
    geometricStalkStructureMap_flat φ
  let : IsLocalHom (algebraMap R (geometricStalk (Spec.map (CommRingCat.ofHom φ)))) := by
    change IsLocalHom (geometricStalkStructureMap φ)
    exact geometricStalkStructureMap_isLocalHom φ
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- The actual sections map of a pointed affine étale neighborhood is étale
and faithfully flat over the local base ring. -/
theorem affineNeighborhood_structure_etale_faithfullyFlat [IsLocalHom φ]
    (V : (Spec (CommRingCat.of R)).Etale)
    (v : (Scheme.pointEtaleNeighborhoods (Spec.map (CommRingCat.ofHom φ))).fiber.obj V)
    [IsAffine V.left] :
    let β := ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.hom.appTop).hom
    β.Etale ∧ β.FaithfullyFlat := by
  let β : R →+* Γ(V.left, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.hom.appTop).hom
  have hβ : β.Etale := geometricNeighborhood_structureMap_etale V
  have : IsLocalRing R := φ.domain_isLocalRing
  refine ⟨hβ, RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
    ⟨(RingHom.Etale.iff_flat_and_formallyUnramified.mp hβ).1, ?_⟩⟩
  intro p
  obtain ⟨q, hq⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
    (geometricStalkStructureMap_faithfullyFlat φ)).2 p
  let s := Spec.map (CommRingCat.ofHom φ)
  refine ⟨PrimeSpectrum.comap (geometricStalkGerm s V v).hom q, ?_⟩
  have hcomp : (geometricStalkGerm s V v).hom.comp β = geometricStalkStructureMap φ :=
    geometricStalkGerm_comp_structure φ V v
  rw [← PrimeSpectrum.comap_comp_apply, hcomp]
  exact hq

/-- Over a domain, flatness embeds the base into the actual geometric stalk
at any geometric point; the base need not itself be local. -/
theorem geometricStalkStructureMap_injective_of_isDomain [IsDomain R] :
    Function.Injective (geometricStalkStructureMap φ) := by
  let A := geometricStalk (Spec.map (CommRingCat.ofHom φ))
  let : Algebra R A := (geometricStalkStructureMap φ).toAlgebra
  let : Module.Flat R A := geometricStalkStructureMap_flat φ
  exact FaithfulSMul.algebraMap_injective R A

end EtaleFundamentalGroups.StrictHenselian
