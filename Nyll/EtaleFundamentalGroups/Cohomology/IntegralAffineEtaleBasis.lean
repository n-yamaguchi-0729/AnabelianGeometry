/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Divisors.Basic
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.DedekindDomain.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstantSheafPushforwardNormal

/-!
# Integral affine objects in the small etale site

For a Dedekind base, every small etale object is covered by integral affine
etale objects. We refine the integral neighbourhoods of Stacks 0357
by affine opens to obtain a cover-dense inclusion.
-/

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory
universe u

namespace EtaleCohomology

theorem isRegularAt_dedekindSpec (R : Type u) [CommRing R] [IsDedekindDomain R]
    (x : Spec (CommRingCat.of R)) :
    (Spec (CommRingCat.of R)).IsRegularAt x := by
  change IsRegularLocalRing ((Spec (CommRingCat.of R)).presheaf.stalk x)
  let p : PrimeSpectrum R := x
  have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := inferInstance
  exact IsRegularLocalRing.of_ringEquiv
    (Spec.stalkIso (CommRingCat.of R) p).symm.commRingCatIsoToRingEquiv

theorem etale_isDomain_stalk_of_dedekind (R : Type u) [CommRing R] [IsDedekindDomain R]
    (V : (Spec (CommRingCat.of R)).Etale) (x : V.left) :
    IsDomain (V.left.presheaf.stalk x) := by
  have : IsNormal (Spec (CommRingCat.of R)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed R)
  exact (isNormal_of_etale (show V.left ⟶ Spec (.of R) from V.hom)).stalk_isDomain x

theorem exists_integral_affine_etale_neighborhood (R : Type u) [CommRing R] [IsDedekindDomain R]
    (V : (Spec (CommRingCat.of R)).Etale) (x : V.left) :
    ∃ W : V.left.Opens, IsAffineOpen W ∧ x ∈ W ∧ IsIntegral (W : Scheme) := by
  have : IsNormal (Spec (CommRingCat.of R)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed R)
  obtain ⟨Z, g, hg, hZ, hx⟩ :=
    Stacks.EtaleCohomology.exists_isIntegral_open_of_etale
      (show V.left ⟶ Spec (.of R) from V.hom) x
  obtain ⟨W, hW, hxW, hWg⟩ :=
    exists_isAffineOpen_mem_and_subset (X := V.left) (x := x) (U := g.opensRange) hx
  have hsub : Set.range W.ι ⊆ Set.range g := by
    rw [Scheme.Opens.range_ι]
    exact hWg
  have : Nonempty ↥W.toScheme := ⟨⟨x, hxW⟩⟩
  exact ⟨W, hW, hxW, isIntegral_of_isOpenImmersion (IsOpenImmersion.lift g W.ι hsub)⟩

theorem exists_affine_integral_etale_cover
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (V : (Spec (CommRingCat.of R)).Etale) :
    ∃ (A : V.left → (Spec (CommRingCat.of R)).Etale)
      (l : ∀ x, A x ⟶ V),
      (∀ x, IsAffine (A x).left ∧ IsIntegral (A x).left) ∧
        Sieve.ofArrows _ l ∈ (Spec (CommRingCat.of R)).smallEtaleTopology V := by
  classical
  obtain ⟨W, hW⟩ := Classical.axiomOfChoice (fun x : V.left =>
    exists_integral_affine_etale_neighborhood R V x)
  let A (x : V.left) : (Spec (CommRingCat.of R)).Etale :=
    MorphismProperty.Over.mk ⊤ ((W x).ι ≫ V.hom) (by infer_instance)
  let l (x : V.left) : A x ⟶ V :=
    MorphismProperty.Over.homMk ((W x).ι) (by rfl)
  have hA (x : V.left) : IsAffine (A x).left ∧ IsIntegral (A x).left := by
    change IsAffine (W x : Scheme) ∧ IsIntegral (W x : Scheme)
    exact ⟨(hW x).1, (hW x).2.2⟩
  refine ⟨A, l, hA, ?_⟩
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  ext y
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  refine ⟨y, ⟨y, (hW y).2.1⟩, ?_⟩
  change (W y).ι ⟨y, (hW y).2.1⟩ = y
  rfl

/-- The full subcategory of affine objects that are integral as schemes. -/
def integralAffineEtaleObjectProperty {X : Scheme.{u}} : ObjectProperty X.Etale :=
  fun A => IsAffine A.left ∧ IsIntegral A.left

/-- The inclusion of integral affine objects into the small etale site. -/
def integralAffineEtaleInclusion (X : Scheme.{u}) :
    integralAffineEtaleObjectProperty (X := X).FullSubcategory ⥤ X.Etale :=
  integralAffineEtaleObjectProperty.ι

theorem integralAffineEtaleInclusion_isCoverDense
    (R : Type u) [CommRing R] [IsDedekindDomain R] :
    (integralAffineEtaleInclusion (Spec (CommRingCat.of R))).IsCoverDense
      (Spec (CommRingCat.of R)).smallEtaleTopology := by
  let X := Spec (CommRingCat.of R)
  let P := integralAffineEtaleObjectProperty (X := X)
  change P.ι.IsCoverDense X.smallEtaleTopology
  refine ⟨fun V => ?_⟩
  obtain ⟨A, l, hA, hc⟩ := exists_affine_integral_etale_cover R V
  apply X.smallEtaleTopology.superset_covering (R := _) ?_ hc
  intro W g hg
  obtain ⟨x, k, rfl⟩ :=
    (Sieve.mem_ofArrows_iff (fun i => P.ι.obj ⟨A i, hA i⟩) l g).mp hg
  exact ⟨⟨⟨A x, hA x⟩, k, l x, rfl⟩⟩

end EtaleCohomology
