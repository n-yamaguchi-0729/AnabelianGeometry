/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Nyll.AlgebraicCurves.Geometry.Deformation.SquareZeroDeformation
public import Nyll.SchemeTheory.LocalGeometry.RationalPointStalk
public import Nyll.SchemeTheory.RingTheory.Smooth.CotangentLifts

/-! # Tangent vectors at a rational point

Separate the equivalence for augmented algebras from the geometric fact that
each pointed square-zero test factors through the spectrum of the stalk.
-/

@[expose] public section

noncomputable section

open CategoryTheory IsLocalRing NeronModelInfra

universe u

namespace AlgebraicGeometry.Scheme

section Augmentation

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R] (π : R →ₐ[K] K)
    (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]

private abbrev AugmentedTests :=
  {a : R →ₐ[K] TrivSqZeroExt K V // ∀ r, (a r).fst = π r}

private def linearTests : ((RingHom.ker π.toRingHom).Cotangent →ₗ[K] V) ≃ AugmentedTests π V := by
  let universal := fun f : (RingHom.ker π.toRingHom).Cotangent →ₗ[K] V =>
    AlgHom.existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap π f
  let test := fun f => (⟨(universal f).choose, (universal f).choose_spec.1.1⟩ :
    AugmentedTests π V)
  have value (f) (a : RingHom.ker π.toRingHom) :
      ((test f).val a).snd = f ((RingHom.ker π.toRingHom).toCotangent a) :=
    (universal f).choose_spec.1.2 a
  refine Equiv.ofBijective test ⟨?_, ?_⟩
  · intro f g h
    apply LinearMap.ext
    intro z
    obtain ⟨a, rfl⟩ := (RingHom.ker π.toRingHom).toCotangent_surjective z
    rw [← value, ← value, h]
  · rintro ⟨a, ha⟩
    obtain ⟨f, eq⟩ := AlgHom.exists_cotangent_linearMap_of_fst_eq π a ha
    exact ⟨f, Subtype.ext ((universal f).choose_spec.2 a ⟨ha, eq⟩).symm⟩

private theorem linearTests_map {W : Type u} [AddCommGroup W] [Module K W]
    [Module Kᵐᵒᵖ W] [IsCentralScalar K W] (φ : V →ₗ[K] W)
    (f : (RingHom.ker π.toRingHom).Cotangent →ₗ[K] V) :
    (linearTests π W (φ ∘ₗ f)).val =
      (TrivSqZeroExt.map φ).comp (linearTests π V f).val := by
  apply Eq.symm
  apply (AlgHom.existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap π
    (φ ∘ₗ f)).choose_spec.2
  constructor
  · intro r
    rw [AlgHom.comp_apply, TrivSqZeroExt.fst_map]
    exact (linearTests π V f).property r
  · intro a
    rw [AlgHom.comp_apply, TrivSqZeroExt.snd_map, LinearMap.comp_apply]
    exact congrArg φ
      ((AlgHom.existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap π f).choose_spec.1.2 a)

variable {X : Scheme.{u}} {x : X ⟶ Spec (.of K)} {pt : Spec (.of K) ⟶ X}

private def geometricTests (j : Spec (.of R) ⟶ X) [Mono j]
    (base : j ≫ x = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (mark : SquareZero.spectrumMap π ≫ j = pt)
    (factor : ∀ v : TangentPoints x pt V, ∃ a : R →+* TrivSqZeroExt K V,
      Spec.map (CommRingCat.ofHom a) ≫ j = v.val) :
    AugmentedTests π V ≃ TangentPoints x pt V := by
  let point (a : AugmentedTests π V) : TangentPoints x pt V :=
    ⟨SquareZero.spectrumMap a.val ≫ j, by
      rw [Category.assoc, base]
      exact SquareZero.spectrumMap_over a.val, by
      have eq : CommRingCat.ofHom a.val.toRingHom ≫
          CommRingCat.ofHom (TrivSqZeroExt.fstHom K K V).toRingHom =
          CommRingCat.ofHom π.toRingHom := CommRingCat.hom_ext (RingHom.ext a.property)
      unfold SquareZero.basePoint SquareZero.spectrumMap
      rw [← Spec.map_comp_assoc, eq]
      exact mark⟩
  refine Equiv.ofBijective point ⟨?_, ?_⟩
  · intro a b e
    have eq : CommRingCat.ofHom a.val.toRingHom = CommRingCat.ofHom b.val.toRingHom :=
      Spec.map_injective ((cancel_mono j).mp (congrArg Subtype.val e))
    exact Subtype.ext (AlgHom.ext fun r => congrArg (fun h => CommRingCat.Hom.hom h r) eq)
  · intro v
    obtain ⟨a, ha⟩ := factor v
    have scalars : CommRingCat.ofHom (algebraMap K R) ≫ CommRingCat.ofHom a =
        CommRingCat.ofHom (algebraMap K (TrivSqZeroExt K V)) := by
      apply Spec.map_injective
      rw [Spec.map_comp, ← base, ← Category.assoc, ha]
      exact v.property.1
    have residue : CommRingCat.ofHom a ≫
        CommRingCat.ofHom (TrivSqZeroExt.fstHom K K V).toRingHom =
        CommRingCat.ofHom π.toRingHom := by
      apply Spec.map_injective
      apply (cancel_mono j).mp
      rw [Spec.map_comp, Category.assoc, ha]
      exact v.property.2.trans mark.symm
    exact ⟨⟨{ a with commutes' := ConcreteCategory.congr_hom scalars },
      ConcreteCategory.congr_hom residue⟩, TangentPoints.ext ha⟩

private theorem geometricTests_apply (j : Spec (.of R) ⟶ X) [Mono j]
    (base : j ≫ x = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (mark : SquareZero.spectrumMap π ≫ j = pt)
    (factor : ∀ v : TangentPoints x pt V, ∃ a : R →+* TrivSqZeroExt K V,
      Spec.map (CommRingCat.ofHom a) ≫ j = v.val)
    (a : AugmentedTests π V) :
    (geometricTests π V j base mark factor a).val = SquareZero.spectrumMap a.val ≫ j := rfl

private theorem tests_map (j : Spec (.of R) ⟶ X) [Mono j]
    (base : j ≫ x = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (mark : SquareZero.spectrumMap π ≫ j = pt)
    (factor : ∀ {V : Type u} [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V]
      [IsCentralScalar K V] (v : TangentPoints x pt V), ∃ a : R →+* TrivSqZeroExt K V,
      Spec.map (CommRingCat.ofHom a) ≫ j = v.val) :
    let tests (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] :=
      (linearTests π V).trans (geometricTests π V j base mark factor)
    ∀ (W : Type u) [AddCommGroup W] [Module K W] [Module Kᵐᵒᵖ W] [IsCentralScalar K W]
      (φ : V →ₗ[K] W) (f : (RingHom.ker π.toRingHom).Cotangent →ₗ[K] V),
      (tests V f).map φ = tests W (φ ∘ₗ f) := by
  intro tests W _ _ _ _ φ f
  apply TangentPoints.ext
  change SquareZero.specMap K φ ≫
      (geometricTests π V j base mark factor (linearTests π V f)).val =
    (geometricTests π W j base mark factor (linearTests π W (φ ∘ₗ f))).val
  rw [geometricTests_apply, geometricTests_apply, linearTests_map]
  exact (Spec.map_comp_assoc (CommRingCat.ofHom (linearTests π V f).val.toRingHom)
    (CommRingCat.ofHom (TrivSqZeroExt.map φ).toRingHom) j).symm

private theorem tests_natural (j : Spec (.of R) ⟶ X) [Mono j]
    (base : j ≫ x = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (mark : SquareZero.spectrumMap π ≫ j = pt)
    (factor : ∀ {V : Type u} [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V]
      [IsCentralScalar K V] (v : TangentPoints x pt V), ∃ a : R →+* TrivSqZeroExt K V,
      Spec.map (CommRingCat.ofHom a) ≫ j = v.val) :
    let tests (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] :=
      (linearTests π V).trans (geometricTests π V j base mark factor)
    ∀ (W : Type u) [AddCommGroup W] [Module K W] [Module Kᵐᵒᵖ W] [IsCentralScalar K W]
      (φ : V →ₗ[K] W) (v : TangentPoints x pt V),
      (tests W).symm (v.map φ) = φ ∘ₗ (tests V).symm v := by
  intro tests W _ _ _ _ φ v
  refine (tests W).symm_apply_eq.mpr ?_
  exact (congrArg (fun u => TangentPoints.map φ u)
    ((tests V).apply_symm_apply v).symm).trans
      (tests_map π V j base mark factor W φ ((tests V).symm v))

end Augmentation

private theorem stalkFactor {K : Type u} [Field K] {X : Scheme.{u}}
    {x : X ⟶ Spec (.of K)} {pt : Spec (.of K) ⟶ X}
    {V : Type u} [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
    (v : TangentPoints x pt V) :
    ∃ a : X.presheaf.stalk (pt (closedPoint K)) →+* TrivSqZeroExt K V,
      Spec.map (CommRingCat.ofHom a) ≫ X.fromSpecStalk (pt (closedPoint K)) = v.val := by
  have : IsLocalHom (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K V).toRingHom).hom :=
    ⟨fun _ h => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h⟩
  have fixed : v.val (closedPoint (TrivSqZeroExt K V)) = pt (closedPoint K) := by
    have h : SquareZero.basePoint K V (closedPoint K) = closedPoint (TrivSqZeroExt K V) := by
      unfold SquareZero.basePoint SquareZero.spectrumMap
      exact Spec_closedPoint
    rw [← h]
    exact congrArg (fun f => (f : _ ⟶ X) (closedPoint K)) v.property.2
  rw [← fixed]
  exact ⟨(stalkClosedPointTo v.val).hom, Spec_stalkClosedPointTo_fromSpecStalk _⟩

theorem exists_tangentPoints_equiv_linearMap_cotangentSpace
    {K : Type u} [Field K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    (pt : Spec (CommRingCat.of K) ⟶ X) (hpt : pt ≫ x = 𝟙 (Spec (CommRingCat.of K))) :
    let _stalkAlg : Algebra K (X.presheaf.stalk (pt.base (IsLocalRing.closedPoint K))) :=
      ((X.presheaf.germ ⊤ (pt.base (IsLocalRing.closedPoint K)) trivial).hom.comp
        (x.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)).toAlgebra
    ∃ γ : ∀ (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V],
        TangentPoints x pt V ≃
          (IsLocalRing.CotangentSpace (X.presheaf.stalk (pt.base (IsLocalRing.closedPoint K)))
            →ₗ[K] V),
      ∀ (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
        (W : Type u) [AddCommGroup W] [Module K W] [Module Kᵐᵒᵖ W] [IsCentralScalar K W]
        (φ : V →ₗ[K] W) (v : TangentPoints x pt V),
        γ W (v.map φ) = φ ∘ₗ γ V v := by
  intro _stalkAlg
  let z := pt (closedPoint K)
  let π := rationalPointStalkAlgHom x pt hpt
  let j := X.fromSpecStalk z
  let tests (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] :=
    (linearTests π V).trans (geometricTests π V (x := x) (pt := pt) j
      (fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra x z)
      (Spec_stalkClosedPointTo_fromSpecStalk pt) stalkFactor)
  have ker : RingHom.ker π.toRingHom = maximalIdeal (X.presheaf.stalk z) :=
    rationalPointStalkAlgHom_ker x pt hpt
  unfold IsLocalRing.CotangentSpace
  rw [← ker]
  refine ⟨fun V _ _ _ _ => (tests V).symm, ?_⟩
  intro V _ _ _ _
  exact tests_natural π V j (fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra x z)
    (Spec_stalkClosedPointTo_fromSpecStalk pt) stalkFactor

end AlgebraicGeometry.Scheme
