/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Nyll.AbelianVarieties.NeronModels.Basic

/-!
# Testing a family on valued points

The two paths from the base to an extension field factor the same algebra map.
This gives the common base for pairing the restriction of an integral point with
the prescribed field-valued point of the generic base.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace NeronModelInfra

/-- An extension preserving the maximal ideal and smooth on residue fields. -/
structure IsIndexOneExtension (R R' : Type u) [CommRing R] [IsLocalRing R]
    [CommRing R'] [IsLocalRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')] : Prop where
  /-- The extended maximal ideal is the maximal ideal upstairs. -/
  map_maximalIdeal :
    (IsLocalRing.maximalIdeal R).map (algebraMap R R') = IsLocalRing.maximalIdeal R'
  /-- The residue field extension is formally smooth. -/
  formallySmooth_residueField :
    Algebra.FormallySmooth (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R')

/-- The residue algebra induced by the identity acts by ordinary multiplication. -/
private theorem residueSelf (R : Type u) [CommRing R] [IsLocalRing R] :
    (IsLocalRing.ResidueField.instAlgebra :
      Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R)) =
      Algebra.id (IsLocalRing.ResidueField R) :=
  by
    apply Algebra.algebra_ext
    intro x
    obtain ⟨_, h⟩ := IsLocalRing.residue_surjective x
    subst x
    rfl

/-- The original local ring is an admissible test extension of itself. -/
theorem IsIndexOneExtension.refl (R : Type u) [CommRing R] [IsLocalRing R] :
    IsIndexOneExtension R R := by
  constructor
  · rw [Algebra.algebraMap_self]
    exact Ideal.map_id _
  · rw [residueSelf R]
    infer_instance

/-- Passing to spectra turns a tower into a factorization of the structure map. -/
private theorem specTower (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] :
    Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) =
      Spec.map (CommRingCat.ofHom (algebraMap A C)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

section PointGenericFibre

variable {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K]
variable {R' : Type u} [CommRing R'] [Algebra R R']
variable {K' : Type u} [CommRing K'] [Algebra R' K'] [Algebra R K']
  [IsScalarTower R R' K'] [Algebra K K'] [IsScalarTower R K K']

/-- The two scalar towers induce the same morphism between their spectra. -/
theorem specMap_algebraMap_comp_specMap_algebraMap
    (R K R' K' : Type u) [CommRing R] [Field K] [Algebra R K]
    [CommRing R'] [Algebra R R'] [CommRing K'] [Algebra R' K'] [Algebra R K']
    [IsScalarTower R R' K'] [Algebra K K'] [IsScalarTower R K K'] :
    Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R R')) =
      Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R K)) :=
  (specTower R R' K').trans (specTower R K K').symm

variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}

/-- Restrict a point of a model to its actual generic fibre. -/
def pointGenericFibre
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f) :
    SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K K')))
      (pullback.snd f (specGenericFibreInclusion R K)) :=
  let base := Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ specGenericFibreInclusion R K
  let integral : SchemeHomOver base f :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ x.val,
      (Category.assoc _ _ _).trans <|
        (congrArg (Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ ·) x.property).trans
          (specMap_algebraMap_comp_specMap_algebraMap R K R' K')⟩
  let fieldPoint : SchemeHomOver base (specGenericFibreInclusion R K) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap K K')), rfl⟩
  ⟨pairOverBase integral fieldPoint, pullback.lift_snd _ _ _⟩

@[simp]
theorem pointGenericFibre_coe_comp_fst
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f) :
    (pointGenericFibre (K := K) (K' := K') x).val ≫
        pullback.fst f (specGenericFibreInclusion R K) =
      Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ x.val :=
  pullback.lift_fst _ _ _

@[simp]
theorem pointGenericFibre_coe_comp_snd
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f) :
    (pointGenericFibre (K := K) (K' := K') x).val ≫
        pullback.snd f (specGenericFibreInclusion R K) =
      Spec.map (CommRingCat.ofHom (algebraMap K K')) :=
  (pointGenericFibre (K := K) (K' := K') x).property

end PointGenericFibre

/-- A chart for each integral model identifies its generic fibre with an open of AK. -/
structure ModelFamily (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    {AK : Scheme.{u}} (gK : AK ⟶ Spec (CommRingCat.of K)) where
  /-- Index type of the family of models. -/
  ι : Type u
  /-- The scheme at each index. -/
  X : ι → Scheme.{u}
  /-- Structure morphism of each model. -/
  str (i : ι) : X i ⟶ Spec (CommRingCat.of R)
  /-- The generic fibre chart of each model. -/
  chart (i : ι) : SchemeHomOver (pullback.snd (str i) (specGenericFibreInclusion R K)) gK
  /-- Each chart is an open immersion. -/
  isOpenImmersion_chart (i : ι) : IsOpenImmersion (chart i).val

attribute [instance] ModelFamily.isOpenImmersion_chart

/-- Valued points must come from integral points in at least one chart. -/
def ModelFamily.CatchesIndexOnePoints
    {R K : Type u} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
    {AK : Scheme.{u}} {gK : AK ⟶ Spec (CommRingCat.of K)} (M : ModelFamily R K gK) : Prop :=
  ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
    [IsLocalHom (algebraMap R R')]
    (K' : Type u) [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    [Algebra R K'] [IsScalarTower R R' K'] [Algebra K K'] [IsScalarTower R K K'],
    IsIndexOneExtension R R' →
    ∀ a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K K'))) gK,
      ∃ (i : M.ι) (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (M.str i)),
        schemeHomOverComp (pointGenericFibre x) (M.chart i) = a

end NeronModelInfra

end
