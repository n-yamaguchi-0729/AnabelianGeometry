/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.NeronModels.Basic
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! Extension of endomorphisms of Néron models. -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace NeronModelInfra

variable {X Y : Scheme.{u}}

section
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]

theorem genericFibreRestrict_endComp (f : X ⟶ Spec (CommRingCat.of R))
    (φ ψ : SchemeHomOver f f) :
    genericFibreRestrict R K f f (schemeHomOverComp φ ψ) =
      schemeHomOverComp (genericFibreRestrict R K f f φ) (genericFibreRestrict R K f f ψ) :=
  genericFibreRestrict_schemeHomOverComp R K f f f φ ψ

end

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]

theorem neronHomRestrict_bijective_of_smooth {f : X ⟶ Spec (CommRingCat.of R)}
    (hf : NeronUniqueExtension R K f) {g : Y ⟶ Spec (CommRingCat.of R)} (hg : Smooth g) :
    Function.Bijective (genericFibreRestrict R K f g) :=
  hf _ _ hg

theorem neronEndRestrict_bijective_of_smooth {f : X ⟶ Spec (CommRingCat.of R)}
    (hf : NeronUniqueExtension R K f) (hsm : Smooth f) :
    Function.Bijective (genericFibreRestrict R K f f) :=
  neronHomRestrict_bijective_of_smooth hf hsm

namespace NeronModelPropertyBundle

variable [IsDedekindDomain R] [IsFractionRing R K] {f : X ⟶ Spec (CommRingCat.of R)}

/-- Restriction and extension for any smooth source, including integral points. -/
noncomputable def homExtensionEquiv (h : NeronModelPropertyBundle R K f)
    {g : Y ⟶ Spec (CommRingCat.of R)} (hg : Smooth g) :
    SchemeHomOver g f ≃ SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)) :=
  Equiv.ofBijective _ (neronHomRestrict_bijective_of_smooth h.neronMapping hg)

theorem homRestrict_bijective (h : NeronModelPropertyBundle R K f)
    {g : Y ⟶ Spec (CommRingCat.of R)} (hg : Smooth g) :
    Function.Bijective (genericFibreRestrict R K f g) :=
  (h.homExtensionEquiv hg).bijective

theorem integralPoints_bijective (h : NeronModelPropertyBundle R K f) :
    Function.Bijective
      (genericFibreRestrict R K f (𝟙 (Spec (CommRingCat.of R)))) :=
  h.homRestrict_bijective inferInstance

/-- Identify endomorphisms with their extensions via the mapping property. -/
noncomputable def endExtensionEquiv
    (h : NeronModelPropertyBundle R K f) :
    SchemeHomOver f f ≃
      SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
        (pullback.snd f (specGenericFibreInclusion R K)) :=
  h.homExtensionEquiv h.smooth

theorem endRestrict_bijective (h : NeronModelPropertyBundle R K f) :
    Function.Bijective (genericFibreRestrict R K f f) :=
  h.endExtensionEquiv.bijective

@[simp]
theorem endExtensionEquiv_apply (h : NeronModelPropertyBundle R K f)
    (φ : SchemeHomOver f f) :
    h.endExtensionEquiv φ = genericFibreRestrict R K f f φ :=
  rfl

@[simp]
theorem endExtensionEquiv_symm_restrict
    (h : NeronModelPropertyBundle R K f) (φ : SchemeHomOver f f) :
    h.endExtensionEquiv.symm (genericFibreRestrict R K f f φ) = φ :=
  h.endExtensionEquiv.symm_apply_apply φ

@[simp]
theorem restrict_endExtensionEquiv_symm
    (h : NeronModelPropertyBundle R K f)
    (ψ : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))) :
    genericFibreRestrict R K f f (h.endExtensionEquiv.symm ψ) = ψ :=
  h.endExtensionEquiv.apply_symm_apply ψ

theorem existsUnique_endExtension (h : NeronModelPropertyBundle R K f)
    (ψ : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃! φ : SchemeHomOver f f, genericFibreRestrict R K f f φ = ψ :=
  h.existsUnique_extension h.smooth ψ

theorem exists_endExtension_hom (h : NeronModelPropertyBundle R K f)
    (u : pullback f (specGenericFibreInclusion R K) ⟶
      pullback f (specGenericFibreInclusion R K))
    (hu : u ≫ pullback.snd f (specGenericFibreInclusion R K) =
      pullback.snd f (specGenericFibreInclusion R K)) :
    ∃ (v : X ⟶ X) (hv : v ≫ f = f), (genericFibreRestrict R K f f ⟨v, hv⟩).val = u :=
  let lifted := h.endExtensionEquiv.symm ⟨u, hu⟩
  ⟨lifted.val, lifted.property, congrArg Subtype.val (h.restrict_endExtensionEquiv_symm ⟨u, hu⟩)⟩

theorem endExtension_unique_hom (h : NeronModelPropertyBundle R K f)
    {v₁ v₂ : X ⟶ X} (hv₁ : v₁ ≫ f = f) (hv₂ : v₂ ≫ f = f)
    (huv : (genericFibreRestrict R K f f ⟨v₁, hv₁⟩).val =
      (genericFibreRestrict R K f f ⟨v₂, hv₂⟩).val) :
    v₁ = v₂ :=
  by
    have eq := congrArg h.endExtensionEquiv.symm
      (show genericFibreRestrict R K f f ⟨v₁, hv₁⟩ = genericFibreRestrict R K f f ⟨v₂, hv₂⟩
        from Subtype.ext huv)
    rw [h.endExtensionEquiv_symm_restrict, h.endExtensionEquiv_symm_restrict] at eq
    exact congrArg Subtype.val eq

theorem endExtensionEquiv_symm_id
    (h : NeronModelPropertyBundle R K f) :
    h.endExtensionEquiv.symm
        (schemeHomOverId (pullback.snd f (specGenericFibreInclusion R K))) =
      schemeHomOverId f :=
  (congrArg h.endExtensionEquiv.symm (genericFibreRestrict_schemeHomOverId R K f).symm).trans
    (h.endExtensionEquiv_symm_restrict _)

private theorem lift_relation (h : NeronModelPropertyBundle R K f)
    {a b c : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))}
    (eq : schemeHomOverComp a b = c) :
    schemeHomOverComp (h.endExtensionEquiv.symm a) (h.endExtensionEquiv.symm b) =
      h.endExtensionEquiv.symm c := by
  apply h.endRestrict_bijective.injective
  simp only [genericFibreRestrict_endComp, h.restrict_endExtensionEquiv_symm, eq]

theorem endExtensionEquiv_symm_comp
    (h : NeronModelPropertyBundle R K f)
    (ψ₁ ψ₂ : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))) :
    h.endExtensionEquiv.symm (schemeHomOverComp ψ₁ ψ₂) =
      schemeHomOverComp (h.endExtensionEquiv.symm ψ₁) (h.endExtensionEquiv.symm ψ₂) :=
  (h.lift_relation (a := ψ₁) (b := ψ₂) rfl).symm

theorem endExtensionEquiv_symm_commute
    (h : NeronModelPropertyBundle R K f)
    {ψ₁ ψ₂ : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))}
    (hcomm : schemeHomOverComp ψ₁ ψ₂ = schemeHomOverComp ψ₂ ψ₁) :
    schemeHomOverComp (h.endExtensionEquiv.symm ψ₁) (h.endExtensionEquiv.symm ψ₂) =
      schemeHomOverComp (h.endExtensionEquiv.symm ψ₂) (h.endExtensionEquiv.symm ψ₁) :=
  (h.lift_relation hcomm).trans (h.endExtensionEquiv_symm_comp ψ₂ ψ₁)

theorem endExtensionEquiv_symm_involution
    (h : NeronModelPropertyBundle R K f)
    {ψ : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))}
    (hinv : schemeHomOverComp ψ ψ =
      schemeHomOverId (pullback.snd f (specGenericFibreInclusion R K))) :
    schemeHomOverComp (h.endExtensionEquiv.symm ψ) (h.endExtensionEquiv.symm ψ) =
      schemeHomOverId f :=
  (h.lift_relation hinv).trans h.endExtensionEquiv_symm_id

theorem existsUnique_familyExtension
    (h : NeronModelPropertyBundle R K f) {J : Type*}
    (T : J → SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃! S : J → SchemeHomOver f f, ∀ j, genericFibreRestrict R K f f (S j) = T j :=
  by
    let E := Equiv.piCongrRight (fun _ : J => h.endExtensionEquiv)
    obtain ⟨S, eq, unique⟩ := E.bijective.existsUnique T
    exact ⟨S, congrFun eq, fun U hu => unique U (funext hu)⟩

theorem familyExtension_relation
    (h : NeronModelPropertyBundle R K f) {J : Type*}
    (T : J → SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    {i j k : J} (hrel : schemeHomOverComp (T i) (T j) = T k) :
    schemeHomOverComp (h.endExtensionEquiv.symm (T i)) (h.endExtensionEquiv.symm (T j)) =
      h.endExtensionEquiv.symm (T k) :=
  h.lift_relation hrel

end NeronModelPropertyBundle
end NeronModelInfra
