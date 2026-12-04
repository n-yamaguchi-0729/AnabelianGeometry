/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.RigidifiedCommutativity
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.TwoAffineCoverCechSectionsOfBaseChangeEquiv
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIffEulerCharSectionsOfEq
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.ModulesInvertibleEulerCharSectionsOfTensorEqAddSub
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.InvertibleIdealEulerCharSectionsOfTensorInvModuleEq
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceEulerCharSectionsOfTensorEq

/-! # Euler degree of actual modulus-rigidified classes -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicCurves.Cohomology.Sheaves.Proofs
  Scheme_IdealSheafData_IsInvertible_eulerChar_sectionsOf_tensor_invModule_eq.Ws31ChiA

namespace AlgebraicGeometry.GeneralizedJacobian.RigidifiedLineBundle

variable {K : Type u} [Field K] {X D : Scheme.{u}}
  (c : X ⟶ Spec (CommRingCat.of K)) (𝒱 : X.TwoAffineOpenCover) (i : D ⟶ X)

/-- Euler characteristic of the actual underlying module. -/
def moduleEulerCharacteristic (L : X.Modules) : ℤ :=
  (Module.finrank K (𝒱.sectionsOf c L).H0 : ℤ) -
    Module.finrank K (𝒱.sectionsOf c L).H1

/-- An actual sheaf isomorphism preserves its Euler characteristic. -/
theorem moduleEulerCharacteristic_iso {L L' : X.Modules} (e : L ≅ L') :
    moduleEulerCharacteristic c 𝒱 L = moduleEulerCharacteristic c 𝒱 L' := by
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := 𝒱.sectionsOf_linearEquiv_of_moduleIso c e
  exact congrArg₂ (fun a b : ℕ => (a : ℤ) - b) e0.finrank_eq e1.finrank_eq

/-- Extension of the ground field preserves Euler characteristic of a line bundle. -/
theorem moduleEulerCharacteristic_baseChange
    (A : Type u) [Field A] [Algebra K A] (L : X.Modules)
    (hL : Scheme.Modules.IsInvertible L) :
    moduleEulerCharacteristic (pullback.snd c (Scheme.TwoAffineOpenCover.specMap K A))
        (𝒱.pullback c A)
        ((Scheme.Modules.pullback (pullback.fst c (Scheme.TwoAffineOpenCover.specMap K A))).obj L) =
      moduleEulerCharacteristic c 𝒱 L := by
  obtain ⟨⟨e1⟩, _, h0⟩ :=
    𝒱.exists_cech_sectionsOf_baseChange_equiv_of_locallyTrivial c L hL.exists_trivialization A
  obtain ⟨e0⟩ := h0 inferInstance
  rw [moduleEulerCharacteristic, moduleEulerCharacteristic, e0.finrank_eq, e1.finrank_eq,
    Module.finrank_baseChange, Module.finrank_baseChange]

variable [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

include 𝒱 in
/-- Euler characteristic is additive under tensor product after subtracting the unit term. -/
theorem moduleEulerCharacteristic_tensor (L N : X.Modules)
    (hL : Scheme.Modules.IsInvertible L) (hN : Scheme.Modules.IsInvertible N) :
    moduleEulerCharacteristic c 𝒱 (L ⊗ N) =
      moduleEulerCharacteristic c 𝒱 L + moduleEulerCharacteristic c 𝒱 N -
        moduleEulerCharacteristic c 𝒱 (𝟙_ X.Modules) := by
  let A := AlgebraicClosure K
  let σ := Scheme.TwoAffineOpenCover.specMap K A
  let Y := Limits.pullback c σ
  let p : Y ⟶ X := pullback.fst c σ
  let π : Y ⟶ Spec (.of A) := pullback.snd c σ
  let W := 𝒱.pullback c A
  have : IsIntegral Y :=
    GeometricallyIntegral.geometrically_isIntegral (f := c) σ _ _ (IsPullback.of_hasPullback _ _)
  have : IsProper π := inferInstanceAs (IsProper (pullback.snd c σ))
  have : SmoothOfRelativeDimension 1 π :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c σ))
  let L' := (Scheme.Modules.pullback p).obj L
  let N' := (Scheme.Modules.pullback p).obj N
  have h := Scheme.Modules.IsInvertible.eulerChar_sectionsOf_tensor_eq_add_sub A π L' N'
    (hL.pullback p) (hN.pullback p) W
  change moduleEulerCharacteristic π W (L' ⊗ N') =
    moduleEulerCharacteristic π W L' + moduleEulerCharacteristic π W N' -
      moduleEulerCharacteristic π W (𝟙_ Y.Modules) at h
  rw [← moduleEulerCharacteristic_iso π W (Scheme.Modules.pullbackTensorObjIso p L N),
    ← moduleEulerCharacteristic_iso π W (Scheme.Modules.pullbackTensorUnitObjIso p)] at h
  exact (moduleEulerCharacteristic_baseChange c 𝒱 A (L ⊗ N) (hL.tensor hN)).symm.trans
    (h.trans (congrArg₂ (· - ·)
      (congrArg₂ (· + ·) (moduleEulerCharacteristic_baseChange c 𝒱 A L hL)
        (moduleEulerCharacteristic_baseChange c 𝒱 A N hN))
      (moduleEulerCharacteristic_baseChange c 𝒱 A (𝟙_ X.Modules)
        (Scheme.Modules.isInvertible_unit X))))

/-- Over any ground field, Euler degree zero is equivalent to algebraic
triviality after pullback to each algebraically closed field. -/
theorem moduleEulerCharacteristic_eq_unit_iff_geometricPullbacks
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) :
    moduleEulerCharacteristic c 𝒱 L = moduleEulerCharacteristic c 𝒱 (𝟙_ X.Modules) ↔
      ∀ (A : Type u) [Field A] [IsAlgClosed A]
        (s : Spec (.of A) ⟶ Spec (.of K)),
        RelPicard.IsAlgEquivZero (pullback.snd c s)
          ((Scheme.Modules.pullback (pullback.fst c s)).obj L) := by
  have hA (A : Type u) [Field A] [IsAlgClosed A] [Algebra K A] :
      let s := Scheme.TwoAffineOpenCover.specMap K A
      RelPicard.IsAlgEquivZero (pullback.snd c s)
        ((Scheme.Modules.pullback (pullback.fst c s)).obj L) ↔
        moduleEulerCharacteristic c 𝒱 L = moduleEulerCharacteristic c 𝒱 (𝟙_ X.Modules) := by
    let s := Scheme.TwoAffineOpenCover.specMap K A
    let Y := Limits.pullback c s
    let p : Y ⟶ X := pullback.fst c s
    let π : Y ⟶ Spec (.of A) := pullback.snd c s
    let W := 𝒱.pullback c A
    have : IsIntegral Y :=
      GeometricallyIntegral.geometrically_isIntegral (f := c) s _ _ (IsPullback.of_hasPullback _ _)
    have : IsProper π := inferInstanceAs (IsProper (pullback.snd c s))
    have : SmoothOfRelativeDimension 1 π :=
      inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c s))
    let L' := (Scheme.Modules.pullback p).obj L
    have h := RelPicard.isAlgEquivZero_iff_eulerChar_sectionsOf_eq A π L' (hL.pullback p) W
    change RelPicard.IsAlgEquivZero π L' ↔
      moduleEulerCharacteristic π W L' = moduleEulerCharacteristic π W (𝟙_ Y.Modules) at h
    rw [← moduleEulerCharacteristic_iso π W (Scheme.Modules.pullbackTensorUnitObjIso p)] at h
    rw [moduleEulerCharacteristic_baseChange c 𝒱 A L hL,
      moduleEulerCharacteristic_baseChange c 𝒱 A (𝟙_ X.Modules)
        (Scheme.Modules.isInvertible_unit X)] at h
    exact h
  constructor
  · intro h A _ _ s
    let : Algebra K A := (Spec.preimage s).hom.toAlgebra
    have hs : Scheme.TwoAffineOpenCover.specMap K A = s := Spec.map_preimage s
    rw [← hs]
    exact (hA A).mpr h
  · intro h
    exact (hA (AlgebraicClosure K)).mp
      (h (AlgebraicClosure K) (Scheme.TwoAffineOpenCover.specMap K (AlgebraicClosure K)))

/-- Euler degree is an additive invariant of actual compatible-isomorphism
classes; its additivity is supplied by the curve tensor Euler theorem. -/
def eulerDegree : Additive (Classes i) →+ ℤ := by
  let f : Classes i → Multiplicative ℤ := Quotient.lift
    (fun M : RigidifiedLineBundle i => Multiplicative.ofAdd
      (moduleEulerCharacteristic c 𝒱 M.L - moduleEulerCharacteristic c 𝒱 (𝟙_ X.Modules)))
    (by
      rintro M N ⟨e⟩
      exact congrArg (fun n : ℤ => Multiplicative.ofAdd
        (n - moduleEulerCharacteristic c 𝒱 (𝟙_ X.Modules)))
        (moduleEulerCharacteristic_iso c 𝒱 e.toIso))
  have hf : ∀ a b : Classes i, f (a * b) = f a * f b := by
    intro a b
    induction a using Quotient.ind with
    | _ M =>
      induction b using Quotient.ind with
      | _ N =>
        change Multiplicative.ofAdd
            (moduleEulerCharacteristic c 𝒱 (M.L ⊗ N.L) -
              moduleEulerCharacteristic c 𝒱 (𝟙_ X.Modules)) =
          Multiplicative.ofAdd ((moduleEulerCharacteristic c 𝒱 M.L -
              moduleEulerCharacteristic c 𝒱 (𝟙_ X.Modules)) +
            (moduleEulerCharacteristic c 𝒱 N.L -
              moduleEulerCharacteristic c 𝒱 (𝟙_ X.Modules)))
        apply congrArg Multiplicative.ofAdd
        rw [moduleEulerCharacteristic_tensor c 𝒱 M.L N.L M.isInvertible N.isInvertible]
        ring
  exact (MonoidHom.mk' f hf).toAdditive

/-- The degree formula evaluates the actual underlying line bundle. -/
theorem eulerDegree_classOf (M : RigidifiedLineBundle i) :
    eulerDegree c 𝒱 i (Additive.ofMul (classOf M)) =
      moduleEulerCharacteristic c 𝒱 M.L -
        moduleEulerCharacteristic c 𝒱 (𝟙_ X.Modules) := rfl

/-- An algebraically trivial actual bundle has Euler degree zero. -/
theorem eulerDegree_eq_zero_of_isAlgEquivZero (M : RigidifiedLineBundle i)
    (hM : RelPicard.IsAlgEquivZero c M.L) :
    eulerDegree c 𝒱 i (Additive.ofMul (classOf M)) = 0 := by
  rw [eulerDegree_classOf]
  have h := RelPicard.IsAlgEquivZero.eulerChar_sectionsOf_tensor_eq c 𝒱 M.L
    (𝟙_ X.Modules) M.isInvertible (Scheme.Modules.isInvertible_unit X) hM
  change moduleEulerCharacteristic c 𝒱 (M.L ⊗ 𝟙_ X.Modules) =
    moduleEulerCharacteristic c 𝒱 (𝟙_ X.Modules) at h
  rw [moduleEulerCharacteristic_iso c 𝒱 (ρ_ M.L)] at h
  exact sub_eq_zero.mpr h

variable [IsAlgClosed K] [IsIntegral X]

/-- Euler degree zero is precisely algebraic triviality of the actual bundle. -/
theorem eulerDegree_classOf_eq_zero_iff (M : RigidifiedLineBundle i) :
    eulerDegree c 𝒱 i (Additive.ofMul (classOf M)) = 0 ↔
      RelPicard.IsAlgEquivZero c M.L := by
  rw [eulerDegree_classOf, sub_eq_zero,
    RelPicard.isAlgEquivZero_iff_eulerChar_sectionsOf_eq K c M.L M.isInvertible 𝒱]
  rfl

end AlgebraicGeometry.GeneralizedJacobian.RigidifiedLineBundle
