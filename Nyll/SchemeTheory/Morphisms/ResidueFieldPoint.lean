/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
import Mathlib.Topology.JacobsonSpace

/-! # Residue-field points of schemes over a field -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.Scheme

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

/-- The ground-field algebra structure on the residue field induced by the structure map. -/
@[instance_reducible]
noncomputable def pointResidueAlgebra (x : X) : Algebra K (X.residueField x) :=
  (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom.toAlgebra

theorem pointResidueAlgebra_specMap (x : X) :
    let _ : Algebra K (X.residueField x) := pointResidueAlgebra f x
    Spec.map (CommRingCat.ofHom (algebraMap K (X.residueField x))) =
      X.fromSpecResidueField x ≫ f := by
  intro a
  exact Spec.map_preimage (X.fromSpecResidueField x ≫ f)

/-- The residue-field point gives a section of the base change to the residue field. -/
noncomputable def pointResidueSection (x : X) :
    let _ : Algebra K (X.residueField x) := pointResidueAlgebra f x
    SchemeHomOver (𝟙 (Spec (CommRingCat.of (X.residueField x))))
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K (X.residueField x))))) := by
  intro a
  exact ⟨pullback.lift (X.fromSpecResidueField x) (𝟙 _)
    (by rw [Category.id_comp, pointResidueAlgebra_specMap f x]), pullback.lift_snd _ _ _⟩

theorem pointResidueAlgebra_finite [LocallyOfFiniteType f] (x : X)
    (hx : IsClosed ({x} : Set X)) :
    let _ : Algebra K (X.residueField x) := pointResidueAlgebra f x
    Module.Finite K (X.residueField x) := by
  intro a
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have hfin : IsFinite (X.fromSpecResidueField x ≫ f) := by
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  exact (IsFinite.SpecMap_iff (Spec.preimage (X.fromSpecResidueField x ≫ f))).mp
    (by rwa [Spec.map_preimage])

/-- A nonempty scheme locally of finite type over a field has a closed point with finite
residue extension for the algebra structure induced by its structure morphism. -/
theorem exists_finite_pointResidueAlgebra [LocallyOfFiniteType f] [Nonempty X] :
    ∃ x : X, IsClosed ({x} : Set X) ∧
      let _ : Algebra K (X.residueField x) := pointResidueAlgebra f x
      Module.Finite K (X.residueField x) := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints
    (X := X) Set.univ_nonempty isOpen_univ.isLocallyClosed
  exact ⟨x, hx, pointResidueAlgebra_finite f x hx⟩

end AlgebraicGeometry.Scheme
