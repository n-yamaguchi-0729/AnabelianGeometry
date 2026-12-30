/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.ClosedCuspResidueConstants
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationArithmeticInertiaKernel
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralLocalizedInertia
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Closed-cusp inertia through an actual constant compositum

Inertia at a closed cusp fixes the constants. In a function field generated
by the original field and the new constants, every original inertia element
therefore lifts to the enlarged-field inertia at the same localized prime.
The pointed field-source comparison preserves the resulting inertia images.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale SchemeTheory
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.CuspidalInertia

universe u

attribute [local instance] normalizationCommAlgGaloisAction normalizationInertiaImageAction

section RestrictionRange

variable (k A F κ L Ω : Type u)
  [Field k] [CommRing A] [Field F] [Field κ] [Field L] [Field Ω]
  [Algebra k A] [Algebra k F] [Algebra k κ] [Algebra k Ω]
  [Algebra A F] [IsFractionRing A F] [Algebra A Ω]
  [Algebra F Ω] [Algebra κ Ω] [Algebra F L] [Algebra κ L] [Algebra L Ω]
  [IsScalarTower A F Ω] [IsScalarTower k A Ω] [IsScalarTower k F Ω]
  [IsScalarTower k κ Ω] [IsScalarTower F L Ω] [IsScalarTower κ L Ω]
  [IsGalois F Ω] [IsAlgClosed κ] [IsAlgClosure k κ]
  (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
  [Algebra.IsAlgebraic k (A ⧸ Q.under A)]

include k in
/-- Native inertia at an algebraic residue cusp belongs to the restriction
image from the actual compositum of new constants and the original field. -/
theorem closedCusp_inertia_le_constantCompositum_restrictionRange
    (hgen : IntermediateField.adjoin κ (Set.range (algebraMap F L)) = ⊤) :
    Q.inertia Gal(Ω/F) ≤
      (AlgEquiv.restrictScalarsHom F : Gal(Ω/L) →* Gal(Ω/F)).range := by
  intro γ hγ
  let d : normalizationDecompositionGroup A F Ω Q := ⟨γ, Q.inertia_le_stabilizer hγ⟩
  have hδ : (γ.restrictScalars k).restrictNormal κ = 1 :=
    (normalization_mem_inertia_iff_restrict_constants_eq_one_of_residue_bijective
      k A F κ Ω Q (closedCusp_constantResidueMap_bijective k A κ Ω Q) d).mp hγ
  have hκ (c : κ) : γ (algebraMap κ Ω c) = algebraMap κ Ω c := by
    calc
      γ (algebraMap κ Ω c) = algebraMap κ Ω (((γ.restrictScalars k).restrictNormal κ) c) :=
        ((γ.restrictScalars k).restrictNormal_commutes κ c).symm
      _ = algebraMap κ Ω c := congrArg (algebraMap κ Ω) (DFunLike.congr_fun hδ c)
  have hL (x : L) : γ (algebraMap L Ω x) = algebraMap L Ω x := by
    have hx : x ∈ IntermediateField.adjoin κ (Set.range (algebraMap F L)) := by
      rw [hgen]
      exact IntermediateField.mem_top
    refine IntermediateField.adjoin_induction κ
      (motive := fun y _ => γ (algebraMap L Ω y) = algebraMap L Ω y) ?_ ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨y, rfl⟩
      rw [← IsScalarTower.algebraMap_apply F L Ω]
      exact γ.commutes y
    · intro c
      rw [← IsScalarTower.algebraMap_apply κ L Ω]
      exact hκ c
    · intro x y _ _ hx hy
      simp only [map_add, hx, hy]
    · intro x _ hx
      simp only [map_inv₀, hx]
    · intro x y _ _ hx hy
      simp only [map_mul, hx, hy]
  let γgeom : Gal(Ω/L) := AlgEquiv.ofCommutes γ hL
  exact ⟨γgeom, AlgEquiv.ext (fun _ => rfl)⟩

end RestrictionRange

private theorem pointed_inertia_map_apply
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω]
    (f : Y ⟶ X) (y : Spec (.of Ω) ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (h : y ≫ f = x) (a : π₁ᵉᵗ(y)) :
    pointedFundamentalGroupHom f y x h a =
      continuousConjAut (eqToIso (congrArg fiber h)) (fundamentalGroupHom f y a) := by
  subst x
  rfl

variable (k A B R F κ L Ω : Type u)
  [Field k] [CommRing A] [CommRing B] [CommRing R] [IsLocalRing R]
  [Field F] [Field κ] [Field L] [Field Ω]
  [Algebra k A] [Algebra k F] [Algebra k κ] [Algebra k Ω]
  [Algebra A B] [Algebra.IsIntegral A B] [Algebra B R]
  [Algebra A F] [IsFractionRing A F]
  [Algebra B L] [IsFractionRing B L] [Algebra R L] [IsFractionRing R L]
  [Algebra F L] [Algebra F Ω] [Algebra κ L] [Algebra κ Ω] [Algebra L Ω]
  [Algebra A Ω] [Algebra B Ω] [Algebra R Ω]
  [IsScalarTower A B Ω] [IsScalarTower B R Ω]
  [IsScalarTower A F Ω] [IsScalarTower k A Ω] [IsScalarTower k F Ω] [IsScalarTower k κ Ω]
  [IsScalarTower F L Ω] [IsScalarTower κ L Ω] [IsScalarTower B L Ω] [IsScalarTower R L Ω]
  [IsGalois F Ω] [IsGalois L Ω] [IsAlgClosed κ] [IsAlgClosure k κ]
  (P : Ideal B) [P.IsPrime] [IsLocalization.AtPrime R P]
  (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
  [Algebra.IsAlgebraic k (A ⧸ Q.under A)]
  (hQover : (Q.comap (normalizationIntegralBaseRingEquiv A B Ω).toRingHom).LiesOver P)
  (hgen : IntermediateField.adjoin κ (Set.range (algebraMap F L)) = ⊤)

include k hQover hgen in
/-- The closed cusp determined by the original prime has the same inertia
image after the constant compositum and actual prime localization. -/
theorem closedCusp_integralLocalized_inertia_image :
    let QB := Q.comap (normalizationIntegralBaseRingEquiv A B Ω).toRingHom
    let q := QB.map (normalizationBaseLocalizationRingMap B R Ω)
    q.IsMaximal ∧
      (q.inertia Gal(Ω/L)).map (AlgEquiv.restrictScalarsHom F) = Q.inertia Gal(Ω/F) := by
  intro QB q
  have h := normalizationIntegralLocalized_inertia_comap A B R F L Ω P Q hQover
  have himage := normalizationIntegralLocalized_inertia_map A B R F L Ω P Q hQover
  have hrange := closedCusp_inertia_le_constantCompositum_restrictionRange k A F κ L Ω Q hgen
  exact ⟨h.1, himage.trans (inf_eq_left.mpr hrange)⟩

variable [IsSepClosure F Ω] [IsSepClosure L Ω] [IsSepClosed Ω]
  {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X)
  (jgeom : Spec (.of L) ⟶ Y) (jarith : Spec (.of F) ⟶ X)
  (hpoint : (Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ jgeom) ≫ f =
    Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ≫ jarith)

include k hQover hgen in
/-- The pointed morphism transports the very same inertia images supplied by
the closed-cusp normalization calculation. -/
theorem closedCusp_integralLocalized_pointed_inertia_image :
    let QB := Q.comap (normalizationIntegralBaseRingEquiv A B Ω).toRingHom
    let q := QB.map (normalizationBaseLocalizationRingMap B R Ω)
    let i := (pointedFundamentalGroupHom f _ _ hpoint).toMonoidHom
    (((q.inertia Gal(Ω/L)).map (fieldSourceAbsoluteGaloisHom L Ω jgeom).toMonoidHom).map i) =
      (Q.inertia Gal(Ω/F)).map (fieldSourceAbsoluteGaloisHom F Ω jarith).toMonoidHom := by
  intro QB q i
  let qgeom := (fieldSourceAbsoluteGaloisHom L Ω jgeom).toMonoidHom
  let qarith := (fieldSourceAbsoluteGaloisHom F Ω jarith).toMonoidHom
  have hcomp : i.comp qgeom = qarith.comp (AlgEquiv.restrictScalarsHom F) := by
    apply MonoidHom.ext
    intro σ
    change pointedFundamentalGroupHom f _ _ hpoint
        (fieldSourceAbsoluteGaloisHom L Ω jgeom σ) =
      fieldSourceAbsoluteGaloisHom F Ω jarith (σ.restrictScalars F)
    rw [pointed_inertia_map_apply]
    exact fieldSourceAbsoluteGaloisHom_naturality F L Ω f jgeom jarith hpoint σ
  have hI := (closedCusp_integralLocalized_inertia_image k A B R F κ L Ω P Q hQover hgen).2
  change ((q.inertia Gal(Ω/L)).map qgeom).map i = _
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map]
  exact congrArg (fun I : Subgroup Gal(Ω/F) => I.map qarith) hI

end AnabelianGeometry.CuspidalInertia
