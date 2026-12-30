/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalMarkedGeometricAbel

/-! # Coefficient action on points of the original curves -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.GeneralizedJacobian
open CategoryTheory CategoryTheory.Limits

namespace EtaleFundamentalGroups.Tame

universe u

section Points

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- A coefficient automorphism acts on points by contravariance of the spectrum
and inverse precomposition on the coefficient ring. -/
@[expose]
def originalPointCoefficientMap (γ : Gal(K/k)) :
    Over.mk (Spec.algebraMap k K) ⟶ Over.mk (Spec.algebraMap k K) :=
  Over.homMk (Spec.map (CommRingCat.ofHom γ.symm.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom γ.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k K)) = _
    rw [← Spec.map_comp]
    exact congrArg (fun r : k →+* K => Spec.map (CommRingCat.ofHom r))
      (RingHom.ext γ.symm.commutes))

end Points

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section NativePoint

variable (E : IntermediateField k K)
  [IsFiniteEtale (Spec.algebraMap k E)] {C X : Scheme.{u}}
  (c : C ⟶ Spec (.of k)) (j : X ⟶ C)

/-- Transporting an original point to the native constant cover intertwines
its coefficient action with the native deck action. -/
theorem constantCoverRationalPointOfOriginal_coefficient (γ : Gal(E/k))
    (P : Over.mk (Spec.algebraMap k E) ⟶ Over.mk (j ≫ c)) :
    constantCoverRationalPointOfOriginal c j (originalPointCoefficientMap γ ≫ P) =
      constantCoverCoefficientRationalPoint k K E c j γ
        (constantCoverRationalPointOfOriginal c j P) := by
  let s := (originalConstantFieldCover k E).hom
  let f := j ≫ c
  let Q := constantCoverRationalPointOfOriginal c j P
  let A := constantCoverRationalPointOfOriginal c j (originalPointCoefficientMap γ ≫ P)
  let B := constantCoverCoefficientRationalPoint k K E c j γ Q
  have hQ : Q.val ≫ pullback.fst s f = 𝟙 _ :=
    (congrArg (Q.val ≫ ·) (constantBaseChangeOpen_structure k E c j)).symm.trans Q.property
  apply Subtype.ext
  change (A.val : Spec (.of E) ⟶ pullback s f) = B.val
  apply pullback.hom_ext
  · have hA : A.val ≫ pullback.fst s f = 𝟙 _ :=
      (congrArg (A.val ≫ ·) (constantBaseChangeOpen_structure k E c j)).symm.trans A.property
    have hB : B.val ≫ pullback.fst s f = 𝟙 _ :=
      (congrArg (B.val ≫ ·) (constantBaseChangeOpen_structure k E c j)).symm.trans B.property
    exact hA.trans hB.symm
  · have hA : A.val ≫ pullback.snd s f = (originalPointCoefficientMap γ ≫ P).left :=
      constantCoverRationalPointOfOriginal_comp c j _
    have hB : B.val ≫ pullback.snd s f =
        Spec.map (CommRingCat.ofHom γ.symm.toRingHom) ≫ Q.val ≫ pullback.snd s f :=
      coefficientBaseChangeRationalPoint_projection k E f γ ⟨Q.val, hQ⟩
    have hP : Q.val ≫ pullback.snd s f = P.left := constantCoverRationalPointOfOriginal_comp c j P
    exact hA.trans ((congrArg (Spec.map (CommRingCat.ofHom γ.symm.toRingHom) ≫ ·) hP).symm.trans
      hB.symm)

end NativePoint

variable {k κ : Type u} [Field k] [Finite k] [Field κ] [Algebra k κ]
  (E : IntermediateField k κ) [FiniteDimensional k E]

/-- Finite-stage scalar extension intertwines the two coefficient actions. -/
theorem originalPointCoefficientMap_comp_intermediateFieldPointMap (γ : Gal(κ/k)) :
    let _ : Finite E := Module.finite_of_finite k
    originalPointCoefficientMap γ ≫ intermediateFieldPointMap E =
      intermediateFieldPointMap E ≫ originalPointCoefficientMap (γ.restrictNormal E) := by
  intro finiteE
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom γ.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom E.val.toRingHom) =
    Spec.map (CommRingCat.ofHom E.val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (γ.restrictNormal E).symm.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun r : E →+* κ => Spec.map (CommRingCat.ofHom r))
  ext a
  let σ := γ.restrictNormal E
  change γ.symm (algebraMap E κ a) = algebraMap E κ (σ.symm a)
  calc
    γ.symm (algebraMap E κ a) = γ.symm (algebraMap E κ (σ (σ.symm a))) :=
      congrArg (fun x : E => γ.symm (algebraMap E κ x)) (σ.apply_symm_apply a).symm
    _ = γ.symm (γ (algebraMap E κ (σ.symm a))) :=
      congrArg γ.symm (γ.restrictNormal_commutes E (σ.symm a))
    _ = _ := γ.symm_apply_apply _

end EtaleFundamentalGroups.Tame
