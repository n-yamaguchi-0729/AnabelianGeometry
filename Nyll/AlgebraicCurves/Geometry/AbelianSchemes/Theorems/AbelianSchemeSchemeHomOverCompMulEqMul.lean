/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.Tactic.Ext
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawCompMulEqMulComp
public import Nyll.SchemeTheory.Fibers.SchemeFibreEndo
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeGeometricallyIntegral
public import Nyll.SchemeTheory.Morphisms.ProperFlatSections
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.CompSectionCompEqIsClosedMap
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair

/-! # Relative rigidity of pointed morphisms -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NeronModelInfra (SchemeHomOver schemeHomOverId)

universe u

namespace GoodReductionJacobian.AbelianSchemePropertyBundle

/-- Test a map on the two axes. The locus where the whole fibre
maps into the unit is closed by openness of the projection. On that
locus properness supplies a common affine chart, proving openness. -/
private theorem axes {A B S : Scheme.{u}} (f : A ⟶ S) (g : B ⟶ S)
    [IsProper f] [Smooth f] [GeometricallyReduced f] [GeometricallyConnected f]
    [IsSeparated g] (e : S ⟶ A) (he : e ≫ f = 𝟙 S) (u : S ⟶ B) (hu : u ≫ g = 𝟙 S)
    (d : pullback f f ⟶ B) (hd : d ≫ g = pullback.fst f f ≫ f)
    (axis : ∀ {T : Scheme.{u}} (i : T ⟶ pullback f f),
      (i ≫ pullback.fst f f = (i ≫ pullback.fst f f ≫ f) ≫ e ∨
       i ≫ pullback.snd f f = (i ≫ pullback.fst f f ≫ f) ≫ e) →
      i ≫ d = (i ≫ pullback.fst f f ≫ f) ≫ u) :
    d = (pullback.fst f f ≫ f) ≫ u := by
  classical
  let p := pullback.fst f f
  let r := pullback.lift (𝟙 A) (f ≫ e)
    (by rw [Category.id_comp, Category.assoc, he, Category.comp_id] : 𝟙 A ≫ f = (f ≫ e) ≫ f)
  have split : r ≫ p = 𝟙 A := pullback.lift_fst _ _ _
  have base : r ≫ p ≫ f = f := by rw [← Category.assoc, split, Category.id_comp]
  have hr : r ≫ d = f ≫ u := by
    have h := axis r (Or.inr (by rw [base]; exact pullback.lift_snd _ _ _))
    rwa [base] at h
  have : IsClosedImmersion (u ≫ g) := by rw [hu]; infer_instance
  have : IsClosedImmersion u := IsClosedImmersion.of_comp u g
  let F := (p '' (d ⁻¹' Set.range u)ᶜ)ᶜ
  have closed : IsClosed F :=
    (p.isOpenMap _
      (u.isClosedEmbedding.isClosed_range.preimage d.continuous).isOpen_compl).isClosed_compl
  have value (z : ↑(pullback f f)) (hz : p z ∈ F) : d z = u (f (p z)) := by
    have mem : d z ∈ Set.range u := by
      by_contra h
      exact hz ⟨z, h, rfl⟩
    obtain ⟨s, hs⟩ := mem
    change d z = u ((pullback.fst f f ≫ f) z)
    have id : g (u s) = s := congrArg (fun l : S ⟶ S ↦ l s) hu
    rw [← hd, Scheme.Hom.comp_apply, ← hs, id]
  have onto (U : A.Opens) (_ : IsAffineOpen U) : Function.Surjective (p.app U) :=
    (bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected p U).2
  have op : IsOpen F := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨V, aff, hv, _⟩ := exists_isAffineOpen_mem_and_subset
      (X := B) (x := u (f x)) (U := ⊤) trivial
    let N : A.Opens := ⟨(p '' (d ⁻¹' (V : Set B))ᶜ)ᶜ,
      (p.isClosedMap _ (V.isOpen.preimage d.continuous).isClosed_compl).isOpen_compl⟩
    have mem : x ∈ N ⊓ ((f ≫ u) ⁻¹ᵁ V) := by
      refine ⟨?_, hv⟩
      rintro ⟨z, out, rfl⟩
      apply out
      change d z ∈ V
      rw [value z hx]
      exact hv
    obtain ⟨U, hu', hxU, hU⟩ := exists_isAffineOpen_mem_and_subset mem
    have agree := eq_on_preimage_of_section p r split onto d (p ≫ f ≫ u)
      (by rw [← Category.assoc, split, Category.id_comp, hr]) U hu' V aff
      (fun z hz ↦ by
        by_contra h
        exact (hU hz).1 ⟨z, h, rfl⟩)
      (fun _ hz ↦ (hU hz).2)
    refine ⟨U, ?_, U.isOpen, hxU⟩
    rintro _ hy ⟨z, out, rfl⟩
    exact out ⟨f (p z), congrArg (fun l : (p ⁻¹ᵁ U).toScheme ⟶ B ↦ l ⟨z, hy⟩) agree.symm⟩
  have section_mem (s : S) : e s ∈ F := by
    rintro ⟨z, out, h⟩
    have mem : z ∈ Set.range (pullback.fst p e) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨s, h.symm⟩
    obtain ⟨y, rfl⟩ := mem
    let j := pullback.fst p e
    have eq : j ≫ p = (j ≫ p ≫ f) ≫ e := by
      rw [← Category.assoc j p f, pullback.condition,
        Category.assoc (pullback.snd p e) e f, he, Category.comp_id]
    exact out ⟨_, congrArg (fun l : pullback p e ⟶ B ↦ l y) (axis j (Or.inl eq)).symm⟩
  have all (x : A) : x ∈ F := by
    have h : f (e (f x)) = f x := congrArg (fun l : S ⟶ S ↦ l (f x)) he
    exact (f.isConnected_preimage_singleton (f x)).isPreconnected.subset_isClopen
      ⟨closed, op⟩ ⟨e (f x), h, section_mem _⟩ (show x ∈ f ⁻¹' {f x} from rfl)
  have result := comp_section_comp_eq_of_isClosedMap_of_surjective_app p r split
    p.isClosedMap onto d (fun z ↦ by rw [← Scheme.Hom.comp_apply, hr]; exact (value z (all _)).symm)
  rw [hr] at result
  exact result.symm.trans (Category.assoc _ _ _).symm

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

theorem schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one
    {R : Type u} [CommRing R] {A B : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} {g : B ⟶ Spec
      (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f) (hB : AbelianSchemePropertyBundle R g)
    (L : RelativeGroupLaw R f) (M : RelativeGroupLaw R g) (φ : SchemeHomOver f g)
    (hφ : NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (CommRingCat.of R)))) φ = M.one (𝟙
      (Spec (CommRingCat.of R)))) :
    ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
        M.mul t (NeronModelInfra.schemeHomOverComp x φ)
          (NeronModelInfra.schemeHomOverComp y φ) := by
  have : Smooth f := hA.smooth
  have : IsProper f := hA.proper
  have : IsProper g := hB.proper
  have : GeometricallyIntegral f := hA.geometricallyIntegral_of_commRing
  have : GeometricallyConnected f := hA.geometricallyConnected_of_commRing
  apply RelativeGroupLaw.multiplicative_of_axes L M φ hφ
  exact axes f g _ (L.one (𝟙 _)).property _ (M.one (𝟙 _)).property

/-- Inversion is a pointed map, hence multiplicative as well as antimultiplicative. -/
theorem isCommutative
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f) (L : RelativeGroupLaw R f) : L.IsCommutative := by
  let ι := L.inv f (schemeHomOverId f)
  have ev {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x : SchemeHomOver t f) :
      x ⊚ ι = L.inv t x := by
    have eq : schemeHomOverComp x.val x.property (schemeHomOverId f) = x :=
      NeronModelInfra.schemeHomOverComp_id_right x
    exact (L.inv_natural f t x.val x.property _).trans (congrArg (L.inv t) eq)
  have unit : L.one (𝟙 _) ⊚ ι = L.one (𝟙 _) := by
    rw [ev]
    let _ := L.pointGroup (𝟙 (Spec (.of R)))
    exact inv_one
  intro T t x y
  let _ := L.pointGroup t
  have h := hA.schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one hA L L ι unit t x y
  rw [ev, ev, ev] at h
  exact inv_injective (h.trans (mul_inv_rev y x).symm)

end GoodReductionJacobian.AbelianSchemePropertyBundle

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace AbelianSchemePropertyBundle_schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one
namespace H2bHomExt

open GoodReductionJacobian

/-- Connectedness for the reduction criterion follows from integrality. -/
theorem connectedSpace_of_bundle {K : Type u} [Field K] {X : Scheme.{u}}
    {q : X ⟶ Spec (.of K)} (hX : AbelianSchemePropertyBundle K q) : ConnectedSpace X := by
  have : IsIntegral X := hX.isIntegral_of_field
  infer_instance

end H2bHomExt
end AbelianSchemePropertyBundle_schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one
end AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
