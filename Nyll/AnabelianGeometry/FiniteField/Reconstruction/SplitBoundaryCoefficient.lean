/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalOpenPointCoefficient
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.BoundaryPointTower

/-! # Coefficient automorphisms fixing a common field of definition -/

public section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.GeneralizedJacobian
open AnabelianGeometry.FiniteField NeronModelInfra

namespace EtaleFundamentalGroups.Tame

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- The coefficient automorphism over an intermediate field fixes the
point map from that field. The inverse accounts for the convention
in the coefficient action on the original points. -/
theorem originalPointCoefficientMap_comp_of_restrictScalars (E : IntermediateField k K)
    (σ : Gal(K/E)) :
    originalPointCoefficientMap (σ.restrictScalars k)⁻¹ ≫ intermediateFieldPointMap E =
      intermediateFieldPointMap E := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
    Spec.map (CommRingCat.ofHom E.val.toRingHom) = Spec.map (CommRingCat.ofHom E.val.toRingHom)
  rw [← Spec.map_comp]
  exact congrArg (fun f : E →+* K => Spec.map (CommRingCat.ofHom f))
    (RingHom.ext (fun a => σ.commutes a))

variable {C X : Scheme} (c : C ⟶ Spec (.of k)) (j : X ⟶ C)

/-- After splitting the boundary every coefficient automorphism over
the new field fixes each marked geometric morphism. -/
theorem coefficient_fixed_of_boundaryPointExtension (E : IntermediateField k K)
    (hE : Function.Surjective (originalBoundaryPointExtension c j E))
    (σ : Gal(K/E)) (x : GeometricBoundaryPoint k K c j) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.val.val = x.val.val := by
  obtain ⟨P, rfl⟩ := hE x
  have h := congrArg (fun t => t ≫ schemeHomOverToOverHom P.val)
    (originalPointCoefficientMap_comp_of_restrictScalars E σ)
  rw [Category.assoc] at h
  exact congrArg (fun t => t.left) h

variable [Algebra.IsAlgebraic k K] [IsProper c] [GeometricallyIntegral c]
  [SmoothOfRelativeDimension 1 c] [IsOpenImmersion j] [Nonempty X]

/-- One finite extension simultaneously defines all the marks and the
specified interior point. This also applies to the empty marked set. -/
theorem exists_splitBoundary_with_openPoint
    (F : IntermediateField k K) [FiniteDimensional k F]
    (x : Over.mk (Spec.algebraMap k K) ⟶ Over.mk (j ≫ c)) :
    ∃ (E : IntermediateField k K) (_ : FiniteDimensional k E),
      F ≤ E ∧ Function.Surjective (originalBoundaryPointExtension c j E) ∧
      ∃ p : Over.mk (Spec.algebraMap k E) ⟶ Over.mk (j ≫ c),
        intermediateFieldPointMap E ≫ p = x := by
  obtain ⟨B, hB, h⟩ := exists_finiteField_boundaryPoints_bijective (κ := K) c j
  have : FiniteDimensional k ↥(B ⊔ F) := IntermediateField.finiteDimensional_sup B F
  obtain ⟨E, hE, hBE, p, _, hp, -⟩ :=
    exists_finiteIntermediateField_point_pair_above (j ≫ c) (B ⊔ F) x x
  exact ⟨E, hE, le_sup_right.trans hBE, (h E (le_sup_left.trans hBE)).surjective, p, hp⟩

end EtaleFundamentalGroups.Tame
