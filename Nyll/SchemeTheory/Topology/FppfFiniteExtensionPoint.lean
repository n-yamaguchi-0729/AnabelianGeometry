/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-! # Finite field extensions refining a cover of a field-valued point -/

@[expose] public section

noncomputable section

universe u w

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K]

/-- A covering sieve over a field contains the map of a finite field extension. -/
theorem exists_finiteExtension_mem_fppfSieve
    (S : Sieve (Spec (.of K))) (hS : S ∈ fppfTopology (Spec (.of K))) :
    ∃ (A : Type u) (_ : Field A) (_ : Algebra K A),
      Module.Finite K A ∧ S (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
  have : fppfPrecoverage.HasIsos := ⟨fun f => Hom.singleton_mem_fppfPrecoverage f⟩
  have : JointlySurjective fppfPrecoverage.{u} :=
    inferInstanceAs (JointlySurjective
      (precoverage ((@Flat : MorphismProperty Scheme.{u}) ⊓ @LocallyOfFinitePresentation)))
  obtain ⟨R, hR, hRS⟩ :=
    (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition
      (J := fppfPrecoverage)).mp hS
  obtain ⟨V, rfl⟩ := Precoverage.mem_iff_exists_zeroHypercover.mp hR
  obtain ⟨j, y, _⟩ := Scheme.Cover.exists_eq V (IsLocalRing.closedPoint K)
  have : LocallyOfFinitePresentation (V.f j) :=
    (Scheme.Cover.map_prop
      (P := (@Flat : MorphismProperty Scheme.{u}) ⊓ @LocallyOfFinitePresentation) V j).2
  have : JacobsonSpace (V.X j) := LocallyOfFiniteType.jacobsonSpace (V.f j)
  obtain ⟨z, _, hz⟩ := nonempty_inter_closedPoints
    (Z := (Set.univ : Set (V.X j))) ⟨y, Set.mem_univ y⟩ isOpen_univ.isLocallyClosed
  let A : Type u := (V.X j).residueField z
  let e := (V.X j).fromSpecResidueField z
  have : IsClosedImmersion e := isClosed_singleton_iff_isClosedImmersion.mp hz
  have hfinite : IsFinite (e ≫ V.f j) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  let φ : CommRingCat.of K ⟶ (V.X j).residueField z := Spec.preimage (e ≫ V.f j)
  let a : Algebra K A := φ.hom.toAlgebra
  have hφ : Spec.map φ = e ≫ V.f j := Spec.map_preimage _
  have hA : Module.Finite K A := by
    have hf : IsFinite (Spec.map φ) := by rwa [hφ]
    rw [IsFinite.SpecMap_iff] at hf
    exact RingHom.finite_algebraMap.mp hf
  refine ⟨A, inferInstance, a, hA, ?_⟩
  change S (Spec.map φ)
  rw [hφ]
  exact S.downward_closed ((Presieve.ofArrows_le_iff.mp hRS) j) e

/-- The finite extension can be selected in the category of schemes over a fixed base. -/
theorem exists_finiteExtension_mem_fppfOverSieve {B : Scheme.{u}}
    (t : Spec (.of K) ⟶ B) (S : Sieve (Over.mk t)) (hS : S ∈ (fppfTopology.over B) (Over.mk t)) :
    ∃ (A : Type u) (_ : Field A) (_ : Algebra K A),
      let s := Spec.map (CommRingCat.ofHom (algebraMap K A))
      let g : Over.mk (s ≫ t) ⟶ Over.mk t := Over.homMk s rfl
      Module.Finite K A ∧ S g := by
  obtain ⟨A, _, _, hfin, hA⟩ := exists_finiteExtension_mem_fppfSieve
    (Sieve.overEquiv (Over.mk t) S) ((GrothendieckTopology.mem_over_iff _ _).mp hS)
  exact ⟨A, inferInstance, inferInstance, hfin, (Sieve.overEquiv_iff _ _).mp hA⟩

/-- Equality of two sections after a locally injective map is witnessed over a
finite extension of the field. -/
theorem exists_finiteExtension_map_eq_of_fppf_locallyInjective {B : Scheme.{u}}
    {F G : (Over B)ᵒᵖ ⥤ Type w} (a : F ⟶ G)
    [Presheaf.IsLocallyInjective (fppfTopology.over B) a]
    (t : Spec (.of K) ⟶ B) (x y : F.obj (op (Over.mk t)))
    (h : a.app _ x = a.app _ y) :
    ∃ (A : Type u) (_ : Field A) (_ : Algebra K A),
      let s := Spec.map (CommRingCat.ofHom (algebraMap K A))
      let g : Over.mk (s ≫ t) ⟶ Over.mk t := Over.homMk s rfl
      Module.Finite K A ∧ F.map g.op x = F.map g.op y :=
  exists_finiteExtension_mem_fppfOverSieve t (Presheaf.equalizerSieve (F := F) x y)
    (Presheaf.equalizerSieve_mem (fppfTopology.over B) a x y h)

/-- A locally surjective map on the fppf site lifts a field-valued section
after a finite extension. -/
theorem exists_finiteExtension_preimage_of_fppf_locallySurjective {B : Scheme.{u}}
    {F G : (Over B)ᵒᵖ ⥤ Type w} (a : F ⟶ G)
    [Presheaf.IsLocallySurjective (fppfTopology.over B) a]
    (t : Spec (.of K) ⟶ B) (y : G.obj (op (Over.mk t))) :
    ∃ (A : Type u) (_ : Field A) (_ : Algebra K A),
      let s := Spec.map (CommRingCat.ofHom (algebraMap K A))
      let g : Over.mk (s ≫ t) ⟶ Over.mk t := Over.homMk s rfl
      Module.Finite K A ∧ G.map g.op y ∈ Set.range (a.app (op (Over.mk (s ≫ t)))) :=
  exists_finiteExtension_mem_fppfOverSieve t (Presheaf.imageSieve a y)
    (Presheaf.imageSieve_mem (fppfTopology.over B) a y)

end AlgebraicGeometry.Scheme
