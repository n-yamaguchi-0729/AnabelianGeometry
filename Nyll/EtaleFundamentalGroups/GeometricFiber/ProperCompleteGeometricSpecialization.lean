/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.SchemeTheory.FiniteEtale.ClopenFull
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteClosedFiberFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperFieldBaseChange
public import Nyll.SchemeTheory.FiniteEtale.BaseChange.PullbackComposition
public import Nyll.EtaleFundamentalGroups.GaloisCategories.EquivalenceFunctoriality
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso

/-!
# Specialization between geometric fibres over a strictly henselian base

The proper henselian-pair comparison of Stacks Tag 0GS2 gives an
equivalence on the residue fibre. Extension of the separably closed
residue field gives the specified geometric closed fibre. The resulting
specialization has the original total-space triangle and is unique for
the chosen path. The complete case follows from adic Hensel lifting.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.FiniteEtale

universe u

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

variable (R : Type u) [CommRing R] [IsLocalRing R]
  [HenselianRing R (IsLocalRing.maximalIdeal R)]
  [IsSepClosed (IsLocalRing.ResidueField R)]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
  {k : Type u} [Field k] [IsSepClosed k]
  (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
  (ι : IsLocalRing.ResidueField R →+* k)
  (hs : s = Spec.map (CommRingCat.ofHom ι) ≫
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))

include ι hs

/-- Any cartesian realization of the geometric closed fiber induces an
equivalence, including either orientation of the chosen pullback. -/
theorem pullback_geometricClosedFiber_isEquivalence_of_henselianRing
    {P : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ Spec (CommRingCat.of k)}
    (h : IsPullback p q f s) : (pullback p).IsEquivalence := by
  let ρ := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let j := Spec.map (CommRingCat.ofHom ι)
  rw [hs] at h
  let t := IsPullback.of_hasPullback f ρ
  have w : p ≫ f = (q ≫ j) ≫ ρ := by
    rw [Category.assoc]
    exact h.w
  let d := t.lift p (q ≫ j) w
  have hd : IsPullback d q (Limits.pullback.snd f ρ) j :=
    IsPullback.of_right' h t
  have : IsProper (Limits.pullback.snd f ρ) := inferInstance
  have : (pullback d).IsEquivalence :=
    pullback_isEquivalence_of_isProper_of_isSepClosed_field_square
      (IsLocalRing.ResidueField R) k ι (Limits.pullback.snd f ρ) d q hd
  have : (pullback (Limits.pullback.fst f ρ)).IsEquivalence :=
    pullback_isEquivalence_closedFiber_of_isProper_of_henselianLocalRing f
  let c : pullback p ≅ pullback (Limits.pullback.fst f ρ) ⋙ pullback d :=
    MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤)
      d (Limits.pullback.fst f ρ) p (t.lift_fst p (q ≫ j) w).symm
  exact Functor.isEquivalence_of_iso c.symm

/-- The geometric closed-fiber comparison has the original projection as
its forward homomorphism. -/
def fundamentalGroupEquivProperCompleteGeometricClosedFiber
    {Ω : Type u} [Field Ω]
    (xs : Spec (CommRingCat.of Ω) ⟶ Limits.pullback f s) :
    π₁ᵉᵗ(xs) ≃ₜ* π₁ᵉᵗ(xs ≫ Limits.pullback.fst f s) := by
  have : (pullback (Limits.pullback.fst f s)).IsEquivalence :=
    pullback_geometricClosedFiber_isEquivalence_of_henselianRing R f s ι hs
      (.of_hasPullback f s)
  exact CategoryTheory.PreGaloisCategory.autEquivOfCompIsoOfEquivalence
    (pullback (Limits.pullback.fst f s))
    (pullbackFiberIso (Limits.pullback.fst f s) xs)

/-- Its forward map is literally induced by the geometric-fiber projection. -/
theorem fundamentalGroupEquivProperCompleteGeometricClosedFiber_apply
    {Ω : Type u} [Field Ω]
    (xs : Spec (CommRingCat.of Ω) ⟶ Limits.pullback f s) (a : π₁ᵉᵗ(xs)) :
    fundamentalGroupEquivProperCompleteGeometricClosedFiber R f s ι hs xs a =
      fundamentalGroupHom (Limits.pullback.fst f s) xs a := rfl

variable {K Ωη Ωs : Type u} [Field K] [Field Ωη] [Field Ωs]
  (η : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
  (xη : Spec (CommRingCat.of Ωη) ⟶ Limits.pullback f η)
  (xs : Spec (CommRingCat.of Ωs) ⟶ Limits.pullback f s)
  (t : fiber (xη ≫ Limits.pullback.fst f η) ≅
    fiber (xs ≫ Limits.pullback.fst f s))

/-- Specialization from the given geometric fiber to the given geometric
closed fiber, retaining both original fiber products and the chosen path. -/
def properCompleteGeometricSpecializationHom : π₁ᵉᵗ(xη) →ₜ* π₁ᵉᵗ(xs) :=
  (ContinuousMonoidHom.ofClass
    (fundamentalGroupEquivProperCompleteGeometricClosedFiber R f s ι hs xs).symm).comp
      ((ContinuousMonoidHom.ofClass
        (CategoryTheory.PreGaloisCategory.continuousConjAut t)).comp
          (fundamentalGroupHom (Limits.pullback.fst f η) xη))

/-- The specialization satisfies the total-space triangle for the actual
geometric-fiber projections and the selected path. -/
theorem properCompleteGeometricSpecializationHom_triangle (a : π₁ᵉᵗ(xη)) :
    fundamentalGroupHom (Limits.pullback.fst f s) xs
        (properCompleteGeometricSpecializationHom R f s ι hs η xη xs t a) =
      CategoryTheory.PreGaloisCategory.continuousConjAut t
        (fundamentalGroupHom (Limits.pullback.fst f η) xη a) := by
  let e := fundamentalGroupEquivProperCompleteGeometricClosedFiber R f s ι hs xs
  change e (e.symm (CategoryTheory.PreGaloisCategory.continuousConjAut t
    (fundamentalGroupHom (Limits.pullback.fst f η) xη a))) = _
  exact e.apply_symm_apply _

/-- For a fixed path the total-space triangle determines specialization
uniquely, so no second choice of inverse can change the map. -/
theorem properCompleteGeometricSpecializationHom_unique
    (sp : π₁ᵉᵗ(xη) →ₜ* π₁ᵉᵗ(xs))
    (hsp : ∀ a, fundamentalGroupHom (Limits.pullback.fst f s) xs (sp a) =
      CategoryTheory.PreGaloisCategory.continuousConjAut t
        (fundamentalGroupHom (Limits.pullback.fst f η) xη a)) :
    sp = properCompleteGeometricSpecializationHom R f s ι hs η xη xs t := by
  apply ContinuousMonoidHom.ext
  intro a
  apply (fundamentalGroupEquivProperCompleteGeometricClosedFiber R f s ι hs xs).injective
  exact (hsp a).trans
    (properCompleteGeometricSpecializationHom_triangle R f s ι hs η xη xs t a).symm

/-- Geometrically connected fibers supply connectedness of the total space
and the path between the given points, without extra existence hypotheses. -/
theorem exists_properCompleteGeometricSpecializationHom
    [GeometricallyConnected f] [IsSepClosed Ωη] [IsSepClosed Ωs] :
    ∃ t : fiber (xη ≫ Limits.pullback.fst f η) ≅
        fiber (xs ≫ Limits.pullback.fst f s),
      ∃ sp : π₁ᵉᵗ(xη) →ₜ* π₁ᵉᵗ(xs), ∀ a,
        fundamentalGroupHom (Limits.pullback.fst f s) xs (sp a) =
          CategoryTheory.PreGaloisCategory.continuousConjAut t
            (fundamentalGroupHom (Limits.pullback.fst f η) xη a) := by
  have : ConnectedSpace ↥(Limits.pullback f s) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.snd f s)
  have : (pullback (Limits.pullback.fst f s)).IsEquivalence :=
    pullback_geometricClosedFiber_isEquivalence_of_henselianRing R f s ι hs
      (.of_hasPullback f s)
  have : ConnectedSpace X :=
    (connectedSpace_iff_of_pullback_full (Limits.pullback.fst f s)).mp inferInstance
  obtain ⟨t⟩ := nonempty_fiber_iso
    (xη ≫ Limits.pullback.fst f η) (xs ≫ Limits.pullback.fst f s)
  exact ⟨t, properCompleteGeometricSpecializationHom R f s ι hs η xη xs t,
    properCompleteGeometricSpecializationHom_triangle R f s ι hs η xη xs t⟩

end AlgebraicGeometry.FiniteEtale
