/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! # Structural maps of function fields of integral schemes -/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/-- The transpose of an affine-valued morphism under the global sections adjunction. -/
def Hom.affineCoefficients {R : CommRingCat.{u}} {C : Scheme.{u}} (c : C ⟶ Spec R) :
    R ⟶ Γ(C, ⊤) :=
  ((ΓSpec.adjunction.homEquiv C (.op R)).symm c).unop

theorem Hom.toSpecΓ_affineCoefficients {R : CommRingCat.{u}} {C : Scheme.{u}}
    (c : C ⟶ Spec R) : C.toSpecΓ ≫ Spec.map c.affineCoefficients = c :=
  (ΓSpec.adjunction.homEquiv C (.op R)).apply_symm_apply c

/-- The map from a stalk spectrum to an affine base is induced by the structure map on sections
followed by the germ. -/
theorem fromSpecStalk_comp_spec
    {R : CommRingCat.{u}} {C : Scheme.{u}} (c : C ⟶ Spec R) (x : C) :
    C.fromSpecStalk x ≫ c =
      Spec.map (CommRingCat.ofHom ((C.presheaf.germ ⊤ x trivial).hom.comp
        (c.appTop.hom.comp (Scheme.ΓSpecIso R).inv.hom))) := by
  calc
    C.fromSpecStalk x ≫ c =
        C.fromSpecStalk x ≫ C.toSpecΓ ≫ Spec.map c.affineCoefficients :=
      congrArg (C.fromSpecStalk x ≫ ·) c.toSpecΓ_affineCoefficients.symm
    _ = Spec.map (c.affineCoefficients ≫ C.presheaf.germ ⊤ x trivial) := by
      rw [fromSpecStalk_toSpecΓ_assoc, Spec.map_comp]
    _ = _ := rfl

end AlgebraicGeometry.Scheme

namespace AlgebraicCurve

/-- The base-field homomorphism into the function field induced by the structure morphism. -/
def baseToFunctionField {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (CommRingCat.of K)) : K →+* C.functionField :=
  have : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
  (c.affineCoefficients ≫ C.germToFunctionField ⊤).hom

/-- The structural coefficient map describes the composite of the
canonical generic-point morphism with the structure morphism. -/
theorem fromSpecStalk_genericPoint_comp_base
    {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (.of K)) :
    C.fromSpecStalk (genericPoint C) ≫ c =
      Spec.map (CommRingCat.ofHom (baseToFunctionField c)) :=
  Scheme.fromSpecStalk_comp_spec c (genericPoint C)

end AlgebraicCurve
