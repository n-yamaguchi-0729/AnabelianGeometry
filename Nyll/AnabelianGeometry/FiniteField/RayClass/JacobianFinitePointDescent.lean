/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.Construction
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.PointModel
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian

/-! # Generalized Jacobian points over finite fields of definition -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.GeneralizedJacobian

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/-- The actual coefficient inclusion of an intermediate field as a map over
the original base, used to extend points of the original group scheme. -/
def intermediateFieldPointMap (E : IntermediateField k L) :
    Over.mk (Spec.algebraMap k L) ⟶ Over.mk (Spec.algebraMap k E) :=
  Over.homMk (Spec.map (CommRingCat.ofHom E.val.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom E.val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k E)) = _
    rw [← Spec.map_comp]
    rfl)

/-- The original points over an intermediate field inject into the points
over the ambient field. -/
theorem intermediateFieldPointMap_comp_injective {X : Over (Spec (.of k))}
    (E : IntermediateField k L) :
    Function.Injective (fun p : Over.mk (Spec.algebraMap k E) ⟶ X =>
      intermediateFieldPointMap E ≫ p) := by
  let s := Spec.map (CommRingCat.ofHom E.val.toRingHom)
  have : Flat s := by
    change Flat (Spec.map (CommRingCat.ofHom E.val.toRingHom))
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    change Module.Flat E L
    have : Module.Free E L := Module.Free.of_divisionRing E L
    exact Module.Flat.of_free
  have : Surjective s := ⟨fun x => ⟨default, Subsingleton.elim _ _⟩⟩
  have : Epi s := Flat.epi_of_flat_of_surjective s
  intro p q h
  apply Over.OverMorphism.ext
  apply (cancel_epi s).mp
  exact congrArg (fun f => f.left) h

/-- Coefficient inclusion acts as a homomorphism on the points of any
commutative group scheme over the original field. -/
def intermediateFieldGroupPointHom (G : CommGrp (Over (Spec (.of k))))
    (E : IntermediateField k L) :
    (Over.mk (Spec.algebraMap k E) ⟶ G.X) →*
      (Over.mk (Spec.algebraMap k L) ⟶ G.X) where
  toFun p := intermediateFieldPointMap E ≫ p
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

variable {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))

/-- Each algebraic-extension point of the actual boundary Jacobian is the
scalar extension of a point over a finite intermediate field. -/
theorem exists_jacobianPoint_finiteIntermediateField [Algebra.IsAlgebraic k L]
    (P : Over.mk (Spec.algebraMap k L) ⟶ (groupScheme c D).X) :
    ∃ (E : IntermediateField k L) (_ : FiniteDimensional k E)
      (Q : Over.mk (Spec.algebraMap k E) ⟶ (groupScheme c D).X),
      intermediateFieldPointMap E ≫ Q = P := by
  have : LocallyOfFiniteType (groupScheme c D).X.hom := (geometry c D).2.1
  have : LocallyOfFinitePresentation (groupScheme c D).X.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨E, hE, Q, hQ, hdesc⟩ := EtaleFundamentalGroups.exists_finiteIntermediateField_point
    k L (groupScheme c D).X.hom P.left (Over.w P)
  exact ⟨E, hE, Over.homMk Q hQ, Over.OverMorphism.ext hdesc⟩

end AlgebraicGeometry.GeneralizedJacobian
