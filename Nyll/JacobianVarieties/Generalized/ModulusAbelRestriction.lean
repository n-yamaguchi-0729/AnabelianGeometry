/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.ModulusAbelCanonicalPoint
public import Nyll.JacobianVarieties.Generalized.ModulusAbelZeroClass
public import Nyll.JacobianVarieties.Generalized.ModulusRestrictionMap
public import Nyll.JacobianVarieties.Generalized.RigidifiedIdealPullbackComparison

/-! # Actual Abel classes commute with restriction of the whole modulus -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory NeronModelInfra
open AlgebraicGeometry.RelPicard

namespace AlgebraicGeometry.GeneralizedJacobian

variable {R : Type u} [CommRing R] {C D D' : Scheme.{u}}
  (c : C ⟶ Spec (CommRingCat.of R)) {i : D ⟶ C} {i' : D' ⟶ C}
  [IsClosedImmersion i] [IsClosedImmersion i'] (j : D' ⟶ D) (w : i' = j ≫ i)

include j w in
/-- Removing a larger modulus leaves an open subscheme of the smaller complement. -/
theorem modulusComplement_le_of_restriction : modulusComplement i ≤ modulusComplement i' := by
  intro x hx hx'
  apply hx
  have h : (i'.ker.support : Set C) ⊆ (i.ker.support : Set C) := by
    rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker]
    apply closure_mono
    rintro _ ⟨y, rfl⟩
    exact ⟨j y, by rw [w, Scheme.Hom.comp_apply]⟩
  exact h hx'

/-- The actual inclusion of open curves induced by a morphism of full moduli. -/
def modulusComplementRestriction :
    Over.mk ((modulusComplement i).ι ≫ c) ⟶
      Over.mk ((modulusComplement i').ι ≫ c) :=
  Over.homMk (C.homOfLE (modulusComplement_le_of_restriction j w)) (by
    change C.homOfLE (modulusComplement_le_of_restriction j w) ≫
      ((modulusComplement i').ι ≫ c) = (modulusComplement i).ι ≫ c
    rw [← Category.assoc, Scheme.homOfLE_ι])

variable [IsProper c] [SmoothOfRelativeDimension 1 c]

/-- The canonical point frame restricts to the canonical frame for the smaller modulus. -/
def modulusCanonicalPointRestrictionIso {T : Over (Spec (CommRingCat.of R))}
    (x : T ⟶ Over.mk ((modulusComplement i).ι ≫ c)) :
    RigidifiedLineBundle.Iso
      ((modulusCanonicalPointBundle c i ⟨x.left, Over.w x⟩).pullback
        (𝟙 _) (modulusRestrictionPullback c j w T.hom)
        (modulusRestrictionPullback_square c j w T.hom))
      (modulusCanonicalPointBundle c i'
        ⟨(x ≫ modulusComplementRestriction c j w).left,
          Over.w (x ≫ modulusComplementRestriction c j w)⟩) := by
  let x₀ : SchemeHomOver T.hom ((modulusComplement i).ι ≫ c) := ⟨x.left, Over.w x⟩
  let x₁ : SchemeHomOver T.hom ((modulusComplement i').ι ≫ c) :=
    ⟨(x ≫ modulusComplementRestriction c j w).left,
      Over.w (x ≫ modulusComplementRestriction c j w)⟩
  let E := RelEffCartierDiv.ofPoint c (x₀.val ≫ (modulusComplement i).ι)
    ((Category.assoc _ _ _).trans x₀.property)
  let E' := RelEffCartierDiv.ofPoint c (x₁.val ≫ (modulusComplement i').ι)
    ((Category.assoc _ _ _).trans x₁.property)
  have hx : x₁.val ≫ (modulusComplement i').ι = x₀.val ≫ (modulusComplement i).ι := by
    change (x.left ≫ C.homOfLE (modulusComplement_le_of_restriction j w)) ≫
      (modulusComplement i').ι = _
    rw [Category.assoc, Scheme.homOfLE_ι]
  have he : E' = E := RelEffCartierDiv.ofPoint_congr c hx
    ((Category.assoc _ _ _).trans x₁.property) ((Category.assoc _ _ _).trans x₀.property)
  exact RigidifiedLineBundle.ofInvertibleIdealPullbackIsoOfEq (𝟙 _)
    (modulusRestrictionPullback c j w T.hom) (modulusRestrictionPullback_square c j w T.hom)
    E.I (RelEffCartierDiv.isInvertible_I E) (modulusPointDivisor_avoids c i x₀)
    E'.I (RelEffCartierDiv.isInvertible_I E') (modulusPointDivisor_avoids c i' x₁)
    ((Scheme.IdealSheafData.comap_id E.I).trans (congrArg RelEffCartierDiv.I he.symm))

/-- Equality of actual rigidified Abel classes, including their canonical modulus frames. -/
theorem modulusRestrictionClasses_abelPoint {T : Over (Spec (CommRingCat.of R))}
    (x : T ⟶ Over.mk ((modulusComplement i).ι ≫ c)) :
    modulusRestrictionClasses c j w T.hom (modulusAbelPointClass c i (T := T) x) =
      modulusAbelPointClass c i' (T := T) (x ≫ modulusComplementRestriction c j w) := by
  let x₀ : SchemeHomOver T.hom ((modulusComplement i).ι ≫ c) := ⟨x.left, Over.w x⟩
  let x₁ : SchemeHomOver T.hom ((modulusComplement i').ι ≫ c) :=
    ⟨(x ≫ modulusComplementRestriction c j w).left,
      Over.w (x ≫ modulusComplementRestriction c j w)⟩
  apply (RigidifiedLineBundle.classOf_eq_iff _ _).mpr
  exact ⟨((modulusAbelBundleAtCanonicalIso c i x₀).pullback _ _ _).trans
    ((modulusCanonicalPointRestrictionIso c j w x).trans
      (modulusAbelBundleAtCanonicalIso c i' x₁).symm)⟩

end AlgebraicGeometry.GeneralizedJacobian
