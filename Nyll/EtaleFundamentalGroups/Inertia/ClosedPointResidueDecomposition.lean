/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationClosedPointNaturality
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointRayInertia
public import Nyll.AlgebraicCurves.Divisors.Modulus.ModulusResidue
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDecomposition
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The original closed point and its original place decomposition group

The existing stalk-to-valuation-ring equivalence supplies an actual local
morphism to the original smooth curve. Its generic morphism is the original
function-field source; its residue morphism is the original closed point,
presented through that same residue-field equivalence. The normal-local
decomposition comparison then applies with no separate membership input.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve TopologicalSpace

namespace EtaleFundamentalGroups.Inertia

open StrictHenselian

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]

/-- The actual valuation ring of the original closed point maps to the
curve through the already constructed original stalk equivalence. -/
def closedPointValuationMorphism (x : closedPoints X) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    Spec (.of (closedPointPlace c x).toValuationSubring) ⟶ X := by
  intro baseAlgebra
  exact Spec.map (CommRingCat.ofHom (closedPointStalkValuationEquiv c x).toRingHom) ≫
    X.fromSpecStalk x.val

/-- The local morphism retains the original generic field source. -/
theorem closedPointValuationMorphism_generic (x : closedPoints X) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    Spec.algebraMap (closedPointPlace c x).toValuationSubring X.functionField ≫
        closedPointValuationMorphism c x = X.fromSpecStalk (genericPoint X) := by
  intro baseAlgebra
  let A := X.presheaf.stalk x.val
  let R := (closedPointPlace c x).toValuationSubring
  have hcoeff : (algebraMap R X.functionField).comp
      (closedPointStalkValuationEquiv c x).toRingHom =
        algebraMap A X.functionField := by
    apply RingHom.ext
    intro a
    exact closedPointStalkValuationEquiv_toFunctionField c x a
  change Spec.algebraMap R X.functionField ≫
    (Spec.map (CommRingCat.ofHom (closedPointStalkValuationEquiv c x).toRingHom) ≫
      X.fromSpecStalk x.val) = _
  rw [← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((algebraMap R X.functionField).comp
    (closedPointStalkValuationEquiv c x).toRingHom)) ≫ X.fromSpecStalk x.val = _
  rw [hcoeff]
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x.val)

/-- The original closed point, with the residue field of its actual place. -/
def closedPointPlaceResiduePoint (x : closedPoints X) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    Spec (.of (closedPointPlace c x).ResidueField) ⟶ X := by
  intro baseAlgebra
  exact Spec.map (CommRingCat.ofHom
      (IsLocalRing.residue (closedPointPlace c x).toValuationSubring)) ≫
    closedPointValuationMorphism c x

/-- This is the original scheme residue point through the residue
equivalence induced by the original stalk-to-valuation-ring equivalence. -/
theorem closedPointPlaceResiduePoint_eq_fromSpecResidueField (x : closedPoints X) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    closedPointPlaceResiduePoint c x =
      Spec.map (CommRingCat.ofHom
        (IsLocalRing.ResidueField.mapEquiv (closedPointStalkValuationEquiv c x)).toRingHom) ≫
        X.fromSpecResidueField x.val := by
  intro baseAlgebra
  let A := X.presheaf.stalk x.val
  let R := (closedPointPlace c x).toValuationSubring
  let e := closedPointStalkValuationEquiv c x
  have : IsLocalHom e.toRingHom := isLocalHom_toRingHom e
  have hcoeff : (IsLocalRing.residue R).comp e.toRingHom =
      (IsLocalRing.ResidueField.mapEquiv e).toRingHom.comp (IsLocalRing.residue A) :=
    (IsLocalRing.ResidueField.map_comp_residue e.toRingHom).symm
  have hspec : Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫
        Spec.map (CommRingCat.ofHom e.toRingHom) =
      Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.mapEquiv e).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun f : A →+* (closedPointPlace c x).ResidueField =>
      Spec.map (CommRingCat.ofHom f)) hcoeff
  change Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫
      (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.fromSpecStalk x.val) =
    Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.mapEquiv e).toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) ≫ X.fromSpecStalk x.val)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ X.fromSpecStalk x.val) hspec).trans (Category.assoc _ _ _))

/-- The place-residue presentation uses the actual base-field scalar map. -/
theorem closedPointPlaceResiduePoint_comp_base (x : closedPoints X) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    closedPointPlaceResiduePoint c x ≫ c = ξ k (closedPointPlace c x).ResidueField := by
  intro baseAlgebra
  let A := X.presheaf.stalk x.val
  let R := (closedPointPlace c x).toValuationSubring
  let e := closedPointStalkValuationEquiv c x
  have : IsLocalHom e.toRingHom := isLocalHom_toRingHom e
  have he (a : k) : e (Modulus.stalkBase c x.val a) = algebraMap k R a := by
    apply Subtype.ext
    change algebraMap R X.functionField (e (Modulus.stalkBase c x.val a)) =
      algebraMap k X.functionField a
    rw [closedPointStalkValuationEquiv_toFunctionField]
    exact (baseToFunctionField_apply_eq_algebraMap_stalk c x.val a).symm
  have hcoeff : (IsLocalRing.ResidueField.mapEquiv e).toRingHom.comp
        (Modulus.residueBase c x.val) =
      algebraMap k (closedPointPlace c x).ResidueField := by
    apply RingHom.ext
    intro a
    change IsLocalRing.ResidueField.map e.toRingHom (Modulus.residueBase c x.val a) = _
    rw [Modulus.residueBase_apply, IsLocalRing.ResidueField.map_residue]
    exact congrArg (IsLocalRing.residue R) (he a)
  let ρ : X.residueField x.val ⟶ CommRingCat.of (closedPointPlace c x).ResidueField :=
    CommRingCat.ofHom (IsLocalRing.ResidueField.mapEquiv e).toRingHom
  have hpoint : closedPointPlaceResiduePoint c x =
      Spec.map ρ ≫ X.fromSpecResidueField x.val :=
    closedPointPlaceResiduePoint_eq_fromSpecResidueField c x
  calc
    closedPointPlaceResiduePoint c x ≫ c =
        (Spec.map ρ ≫ X.fromSpecResidueField x.val) ≫ c :=
      congrArg (fun f => f ≫ c) hpoint
    _ = Spec.map ρ ≫ (X.fromSpecResidueField x.val ≫ c) := Category.assoc _ _ _
    _ = Spec.map ρ ≫ Spec.map (CommRingCat.ofHom (Modulus.residueBase c x.val)) :=
      congrArg (fun f => Spec.map ρ ≫ f) (Modulus.fromSpecResidueField_comp_residueBase c x.val)
    _ = Spec.map (CommRingCat.ofHom (Modulus.residueBase c x.val) ≫ ρ) :=
      (Spec.map_comp _ _).symm
    _ = Spec.map (CommRingCat.ofHom (algebraMap k (closedPointPlace c x).ResidueField)) :=
      congrArg (fun f : k →+* (closedPointPlace c x).ResidueField =>
        Spec.map (CommRingCat.ofHom f)) hcoeff

attribute [local instance] FunctionField.placeAmbientAlgebra FunctionField.placeAmbientTower

/-- Every actual Galois value of the original closed point is the generic
image of an element of the original place decomposition group, at one
constructed comparison of fibers. The closed point and prime are retained. -/
theorem exists_closedPoint_fiberIso_normalizationDecomposition (x : closedPoints X) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    let v := closedPointPlace c x
    let Ω := SeparableClosure X.functionField
    ∀ (κ : Type u) [Field κ] [Algebra v.ResidueField κ]
      [IsSepClosure v.ResidueField κ] [IsSepClosed κ]
      (Q : Ideal (integralClosure v.toValuationSubring Ω)) [Q.IsMaximal],
    ∃ t : fiber (ξ v.ResidueField κ ≫ closedPointPlaceResiduePoint c x) ≅
        fiber (X.genericExtensionMorphism Ω),
      ∀ σ : Gal(κ/v.ResidueField),
        ∃ d : (normalizationDecompositionGroup v.toValuationSubring X.functionField Ω Q).carrier,
          repointedFieldPointGaloisHom v.ResidueField κ
              (closedPointPlaceResiduePoint c x) (X.genericExtensionMorphism Ω) t σ =
            fieldSourceAbsoluteGaloisHom X.functionField Ω
              (X.fromSpecStalk (genericPoint X)) d.val := by
  intro baseAlgebra v Ω κ fieldκ residueAlgebra residueClosure closedκ Q maximalQ
  have hQ : Q.under v.toValuationSubring = IsLocalRing.maximalIdeal v.toValuationSubring :=
    IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under v.toValuationSubring Q)
  have h := exists_residuePoint_fiberIso_normalizationDecomposition_on_scheme
    v.toValuationSubring X.functionField Ω κ Q hQ (closedPointValuationMorphism c x)
  dsimp only at h
  rw [closedPointValuationMorphism_generic] at h
  exact h

end EtaleFundamentalGroups.Inertia
