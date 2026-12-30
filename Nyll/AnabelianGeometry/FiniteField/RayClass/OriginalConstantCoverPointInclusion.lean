/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalMarkedGeometricAbel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantIntermediateInclusion
public import Nyll.GaloisCohomology.Kummer.Concrete.FixedSubgroupTopology

/-! # Scalar extension in the original constant-cover coordinates -/

public section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.GeneralizedJacobian
open CategoryTheory CategoryTheory.Limits

namespace EtaleFundamentalGroups.Tame

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  (E F : IntermediateField k κ) [IsFiniteEtale (Spec.algebraMap k E)]
  [IsFiniteEtale (Spec.algebraMap k F)] (hEF : E ≤ F) {C X : Scheme.{u}}
  (c : C ⟶ Spec (.of k)) (j : X ⟶ C)

/-- The native constant-cover point of an extended point projects to the
same scalar extension of the original native point. -/
theorem constantCoverRationalPointOfOriginal_inclusion
    (P : Over.mk (Spec.algebraMap k E) ⟶ Over.mk (j ≫ c)) :
    (constantCoverRationalPointOfOriginal c j (intermediateFieldPointInclusion hEF ≫ P)).val ≫
        constantIntermediatePullbackMap k κ E F hEF (j ≫ c) =
      Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hEF).toRingHom) ≫
        (constantCoverRationalPointOfOriginal c j P).val := by
  let f := j ≫ c
  let sE : Spec (.of E) ⟶ Spec (.of k) := Spec.algebraMap k E
  let sF : Spec (.of F) ⟶ Spec (.of k) := Spec.algebraMap k F
  let r : pullback sF f ⟶ pullback sE f := constantIntermediatePullbackMap k κ E F hEF f
  let i : Spec (.of F) ⟶ Spec (.of E) :=
    Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hEF).toRingHom)
  let Q := constantCoverRationalPointOfOriginal c j P
  let R := constantCoverRationalPointOfOriginal c j (intermediateFieldPointInclusion hEF ≫ P)
  let q : Spec (.of E) ⟶ pullback sE f := Q.val
  let w : Spec (.of F) ⟶ pullback sF f := R.val
  have hQ : q ≫ pullback.fst sE f = 𝟙 _ :=
    (congrArg (Q.val ≫ ·) (constantBaseChangeOpen_structure k E c j)).symm.trans Q.property
  have hR : w ≫ pullback.fst sF f = 𝟙 _ :=
    (congrArg (R.val ≫ ·) (constantBaseChangeOpen_structure k F c j)).symm.trans R.property
  change w ≫ r = i ≫ q
  apply pullback.hom_ext
  · have hr : r ≫ pullback.fst sE f = pullback.fst sF f ≫ i :=
      constantIntermediatePullbackMap_fst k κ E F hEF f
    calc
      _ = w ≫ r ≫ pullback.fst sE f := Category.assoc _ _ _
      _ = w ≫ pullback.fst sF f ≫ i := congrArg (w ≫ ·) hr
      _ = (w ≫ pullback.fst sF f) ≫ i := (Category.assoc _ _ _).symm
      _ = i := (congrArg (· ≫ i) hR).trans (Category.id_comp _)
      _ = i ≫ q ≫ pullback.fst sE f :=
        (Category.comp_id i).symm.trans (congrArg (i ≫ ·) hQ).symm
      _ = _ := (Category.assoc _ _ _).symm
  · have hr : r ≫ pullback.snd sE f = pullback.snd sF f :=
      constantIntermediatePullbackMap_snd k κ E F hEF f
    have hQE : q ≫ pullback.snd sE f = P.left :=
      constantCoverRationalPointOfOriginal_comp c j P
    have hRF : w ≫ pullback.snd sF f = i ≫ P.left :=
      constantCoverRationalPointOfOriginal_comp c j (intermediateFieldPointInclusion hEF ≫ P)
    calc
      _ = w ≫ r ≫ pullback.snd sE f := Category.assoc _ _ _
      _ = w ≫ pullback.snd sF f := congrArg (w ≫ ·) hr
      _ = i ≫ P.left := hRF
      _ = i ≫ q ≫ pullback.snd sE f := (congrArg (i ≫ ·) hQE).symm
      _ = _ := (Category.assoc _ _ _).symm

end EtaleFundamentalGroups.Tame

namespace KummerTheory

universe v

/-- The fixing-subgroup comparison reads an element on a smaller coefficient
field as the restriction of the same automorphism. -/
theorem fixingSubgroupContinuousEquiv_restrictScalars {k κ : Type v}
    [Field k] [Field κ] [Algebra k κ] (E F : IntermediateField k κ)
    [FiniteDimensional k E] [FiniteDimensional k F]
    (hEF : E ≤ F) (σ : F.fixingSubgroup) :
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let _ : IsScalarTower E F κ := IsScalarTower.of_algebraMap_eq' rfl
    fixingSubgroupContinuousEquiv E ⟨σ.val, IntermediateField.fixingSubgroup_le hEF σ.property⟩ =
      (fixingSubgroupContinuousEquiv F σ).restrictScalars E := by
  intro coeff tower
  ext a
  rfl

end KummerTheory
