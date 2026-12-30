/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor

/-! # Split square-zero tests and bundles with trivial restriction -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TrivSqZeroExt NeronModelInfra

namespace AlgebraicGeometry

namespace SquareZero

variable (K : Type u) [Field K]
variable (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]

instance isLocalRing : IsLocalRing (TrivSqZeroExt K V) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun z => by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_isUnit_fst, fst_sub, fst_one]
    exact IsLocalRing.isUnit_or_isUnit_one_sub_self z.fst

instance isLocalRing' : IsLocalRing (CommRingCat.of (TrivSqZeroExt K V)) :=
  SquareZero.isLocalRing K V

/-- Contravariant map on spectra of algebras over a fixed ring. -/
abbrev spectrumMap {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (g : A →ₐ[R] B) : Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom g.toRingHom)

theorem spectrumMap_over {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (g : A →ₐ[R] B) :
    spectrumMap g ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  rw [spectrumMap, ← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun a => g.commutes a)

/-- Spectrum of the square-zero extension. -/
abbrev spec : Scheme.{u} := Spec (CommRingCat.of (TrivSqZeroExt K V))

/-- Structure morphism to the base. -/
def toBase : spec K V ⟶ Spec (CommRingCat.of K) :=
  spectrumMap (Algebra.ofId K (TrivSqZeroExt K V))

/-- The point induced by reduction. -/
def basePoint : Spec (CommRingCat.of K) ⟶ spec K V :=
  spectrumMap (fstHom K K V)

@[reassoc (attr := simp)]
theorem basePoint_toBase : basePoint K V ≫ toBase K V = 𝟙 _ :=
  (spectrumMap_over (fstHom K K V)).trans (Spec.map_id (.of K))

/-- The reduction point over the base. -/
def basePointOver : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (toBase K V) :=
  ⟨_, basePoint_toBase K V⟩

@[simp] theorem basePointOver_coe : (basePointOver K V).val = basePoint K V := rfl

variable {V}
variable {W : Type u} [AddCommGroup W] [Module K W] [Module Kᵐᵒᵖ W] [IsCentralScalar K W]
variable {W' : Type u} [AddCommGroup W'] [Module K W'] [Module Kᵐᵒᵖ W'] [IsCentralScalar K W']

/-- Map on spectra induced by a linear map. -/
def specMap (φ : V →ₗ[K] W) : spec K W ⟶ spec K V :=
  spectrumMap (TrivSqZeroExt.map φ)

@[reassoc (attr := simp)]
theorem specMap_toBase (φ : V →ₗ[K] W) : specMap K φ ≫ toBase K V = toBase K W :=
  spectrumMap_over (TrivSqZeroExt.map φ)

@[reassoc (attr := simp)]
theorem basePoint_specMap (φ : V →ₗ[K] W) : basePoint K W ≫ specMap K φ = basePoint K V := by
  unfold basePoint specMap spectrumMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun a => fst_map φ a)

theorem specMap_id : specMap K (LinearMap.id : V →ₗ[K] V) = 𝟙 _ := by
  rw [specMap, TrivSqZeroExt.map_id]
  exact Spec.map_id _

theorem specMap_comp (φ : V →ₗ[K] W) (ψ : W →ₗ[K] W') :
    specMap K (ψ ∘ₗ φ) = specMap K ψ ≫ specMap K φ := by
  unfold specMap
  rw [TrivSqZeroExt.map_comp_map]
  exact Spec.map_comp (CommRingCat.ofHom (TrivSqZeroExt.map φ).toRingHom)
    (CommRingCat.ofHom (TrivSqZeroExt.map ψ).toRingHom)

/-- The induced morphism over the base. -/
def specMapOver (φ : V →ₗ[K] W) : SchemeHomOver (toBase K W) (toBase K V) :=
  ⟨_, specMap_toBase K φ⟩

@[simp] theorem specMapOver_coe (φ : V →ₗ[K] W) : (specMapOver K φ).val = specMap K φ := rfl

end SquareZero

section TangentPoints

variable {K : Type u} [Field K] {X : Scheme.{u}}

/-- Lifts of an arrow through a pointed test scheme. -/
def PointedLifts {S D X : Scheme.{u}} (p : D ⟶ S) (s : S ⟶ D) (x : X ⟶ S) (a : S ⟶ X) :=
  {v : D ⟶ X // v ≫ x = p ∧ s ≫ v = a}

/-- Tangent points of the deformation. -/
def TangentPoints (x : X ⟶ Spec (CommRingCat.of K)) (pt : Spec (CommRingCat.of K) ⟶ X)
    (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] : Type u :=
  PointedLifts (SquareZero.toBase K V) (SquareZero.basePoint K V) x pt

namespace TangentPoints

variable {x : X ⟶ Spec (CommRingCat.of K)} {pt : Spec (CommRingCat.of K) ⟶ X}
variable {V : Type u} [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
variable {W : Type u} [AddCommGroup W] [Module K W] [Module Kᵐᵒᵖ W] [IsCentralScalar K W]

@[ext] theorem ext {v v' : TangentPoints x pt V} (h : v.val = v'.val) : v = v' := Subtype.ext h

/-- Transport of tangent points. -/
def map (φ : V →ₗ[K] W) (v : TangentPoints x pt V) : TangentPoints x pt W :=
  let w := NeronModelInfra.schemeHomOverComp (SquareZero.specMapOver K φ)
    (⟨v.val, v.property.1⟩ : SchemeHomOver (SquareZero.toBase K V) x)
  ⟨w.val, w.property, (SquareZero.basePoint_specMap_assoc K φ v.val).trans v.property.2⟩

@[simp] theorem map_coe (φ : V →ₗ[K] W) (v : TangentPoints x pt V) :
    (v.map φ).val = SquareZero.specMap K φ ≫ v.val := rfl

end TangentPoints

end TangentPoints

namespace RelPicard

variable {K : Type u} [Field K] {C : Scheme.{u}}

/-- Bundles restricting to the neutral Picard class along a test morphism. -/
def TrivialRestriction {R : Type u} [CommRing R] {Y D S : Scheme.{u}}
    (f : Y ⟶ Spec (.of R)) (a : SchemeHomOver (𝟙 (Spec (.of R))) f)
    {d : D ⟶ Spec (.of R)} {s : S ⟶ Spec (.of R)} (j : SchemeHomOver s d) :=
  {M : RigidifiedLineBundle f a d // Nonempty ((M.pullbackAlong j).L ≅
    (RigidifiedLineBundle.unit (c := f) (ε := a) s).L)}

/-- Deformations trivial after reduction. -/
def TrivialModDeformations (c : C ⟶ Spec (CommRingCat.of K))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c)
    (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] : Type (u +
      1) :=
  TrivialRestriction c ε (SquareZero.basePointOver K V)

namespace TrivialModDeformations

variable {c : C ⟶ Spec (CommRingCat.of K)} {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c}
variable {V : Type u} [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
variable {W : Type u} [AddCommGroup W] [Module K W] [Module Kᵐᵒᵖ W] [IsCentralScalar K W]

theorem postComp_specMapOver_basePointOver (φ : V →ₗ[K] W) :
    postComp (SquareZero.specMapOver K φ) (SquareZero.basePointOver K W) = SquareZero.basePointOver
      K V :=
  Subtype.ext (SquareZero.basePoint_specMap K φ)

/-- Transport of deformations along a linear map. -/
def map (φ : V →ₗ[K] W) (L : TrivialModDeformations c ε V) : TrivialModDeformations c ε W := by
  refine ⟨L.val.pullbackAlong (SquareZero.specMapOver K φ), ?_⟩
  have h := L.val.pullbackAlongPullbackAlongIso (SquareZero.specMapOver K φ)
    (SquareZero.basePointOver K W)
  rw [postComp_specMapOver_basePointOver] at h
  exact ⟨h ≪≫ L.property.some⟩

@[simp] theorem map_coe (φ : V →ₗ[K] W) (L : TrivialModDeformations c ε V) :
    (L.map φ).val = L.val.pullbackAlong (SquareZero.specMapOver K φ) := rfl

end TrivialModDeformations

end RelPicard

end AlgebraicGeometry

end
