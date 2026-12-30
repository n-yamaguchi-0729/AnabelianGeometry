/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Action

/-! # Restriction over a base and translations by sections -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X T : Scheme.{u}}

/-- Restriction to the entire inverse image of an open of the base. -/
abbrev onBaseOpen (q : X ⟶ T) (U : T.Opens) := pullback (q ⁻¹ᵁ U).ι

/-- The two modules become isomorphic locally on the base. -/
def LocallyIsoOver (q : X ⟶ T) (M N : X.Modules) : Prop :=
  ∀ x : T, ∃ U : T.Opens, x ∈ U ∧ Nonempty ((onBaseOpen q U).obj M ≅ (onBaseOpen q U).obj N)

namespace LocallyIsoOver

variable {q : X ⟶ T} {M M' M'' : X.Modules}

/-- Restrict an isomorphism to a smaller base open. -/
def restrict {U V : T.Opens} (hVU : V ≤ U)
    (e : (onBaseOpen q U).obj M ≅ (onBaseOpen q U).obj M') :
    (onBaseOpen q V).obj M ≅ (onBaseOpen q V).obj M' :=
  let h : q ⁻¹ᵁ V ≤ q ⁻¹ᵁ U := fun _ hx => hVU hx
  let cmp := pullbackComp (X.homOfLE h) (q ⁻¹ᵁ U).ι ≪≫ pullbackCongr (X.homOfLE_ι h)
  (cmp.app M).symm ≪≫ (pullback (X.homOfLE h)).mapIso e ≪≫ cmp.app M'

theorem of_iso (q : X ⟶ T) {M M' : X.Modules} (e : M ≅ M') : LocallyIsoOver q M M' := by
  intro x
  exact ⟨⊤, trivial, Nonempty.intro ((onBaseOpen q ⊤).mapIso e)⟩

theorem rfl : LocallyIsoOver q M M := fun _ => ⟨⊤, trivial, ⟨Iso.refl _⟩⟩

theorem symm (h : LocallyIsoOver q M M') : LocallyIsoOver q M' M := by
  intro x
  exact (h x).imp fun U hU => ⟨hU.1, hU.2.map Iso.symm⟩

theorem trans (h : LocallyIsoOver q M M') (h' : LocallyIsoOver q M' M'') :
    LocallyIsoOver q M M'' := by
  intro x
  obtain ⟨U, hu, left⟩ := h x
  obtain ⟨V, hv, right⟩ := h' x
  refine ⟨U ⊓ V, ⟨hu, hv⟩, ?_⟩
  exact left.elim fun i => right.map fun j =>
    restrict (q := q) inf_le_left i ≪≫ restrict (q := q) inf_le_right j

end LocallyIsoOver

end AlgebraicGeometry.Scheme.Modules

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R] {A T : Scheme.{u}} {f : A ⟶ Spec (.of R)}
  (L : RelativeGroupLaw R f) (t : T ⟶ Spec (.of R))

/-- The first projection as a point over the base. -/
def fstPoint (_L : RelativeGroupLaw R f) (t : T ⟶ Spec (.of R)) :=
  (projections f t).1

/-- Pull the given point back along the second projection. -/
def sndPoint (_L : RelativeGroupLaw R f) (t : T ⟶ Spec (.of R)) (x : SchemeHomOver t f) :=
  NeronModelInfra.schemeHomOverComp (projections f t).2 x

@[simp] theorem fstPoint_coe : (L.fstPoint t).val = pullback.fst f t := rfl

@[simp] theorem sndPoint_coe (x : SchemeHomOver t f) :
    (L.sndPoint t x).val = pullback.snd f t ≫ x.val :=
  NeronModelInfra.schemeHomOverComp_coe (projections f t).2 x

theorem sndPoint_one : L.sndPoint t (L.one t) = L.one (pullback.snd f t ≫ t) :=
  L.one_natural t _ (pullback.snd f t) rfl

/-- Right multiplication by the given point after base change. -/
def mulRight (x : SchemeHomOver t f) : pullback f t ⟶ A :=
  (L.mul _ (L.fstPoint t) (L.sndPoint t x)).val

theorem mulRight_over (x : SchemeHomOver t f) : L.mulRight t x ≫ f = pullback.snd f t ≫ t :=
  (L.mul _ (L.fstPoint t) (L.sndPoint t x)).property

theorem mulRight_one : L.mulRight t (L.one t) = pullback.fst f t :=
  congrArg Subtype.val ((congrArg (L.mul _ (L.fstPoint t)) (L.sndPoint_one t)).trans
    (L.mul_one _ _))

/-- Translation by a section of the group scheme. -/
def translate (x : SchemeHomOver (𝟙 (Spec (.of R))) f) : A ⟶ A :=
  (L.mul f idPoint (NeronModelInfra.schemeHomOverComp ⟨f, Category.comp_id f⟩ x)).val

theorem translate_over (x : SchemeHomOver (𝟙 (Spec (.of R))) f) : L.translate x ≫ f = f :=
  (L.mul f idPoint (NeronModelInfra.schemeHomOverComp ⟨f, Category.comp_id f⟩ x)).property

theorem translate_one : L.translate (L.one (𝟙 (Spec (.of R)))) = 𝟙 A :=
  congrArg Subtype.val ((congrArg (L.mul f idPoint)
    (L.one_natural (𝟙 (Spec (.of R))) f f (Category.comp_id f))).trans (L.mul_one _ _))

/-- The translated bundle is locally isomorphic to the original over the base. -/
def IsInStabilizer (L : RelativeGroupLaw R f) (𝓛 : A.Modules) (t : T ⟶ Spec (.of R))
    (x : SchemeHomOver t f) :=
  let restrict := fun a : pullback f t ⟶ A => (Scheme.Modules.pullback a).obj 𝓛
  Scheme.Modules.LocallyIsoOver (pullback.snd f t) (restrict (L.mulRight t x))
    (restrict (pullback.fst f t))

theorem isInStabilizer_one (L : RelativeGroupLaw R f) (𝓛 : A.Modules) (t : T ⟶ Spec (.of R)) :
    L.IsInStabilizer 𝓛 t (L.one t) := by
  unfold IsInStabilizer
  rw [L.mulRight_one]
  exact Scheme.Modules.LocallyIsoOver.rfl

theorem isInStabilizer_unit (x : SchemeHomOver t f) :
    L.IsInStabilizer (SheafOfModules.unit A.ringCatSheaf) t x := by
  apply Scheme.Modules.LocallyIsoOver.of_iso
  exact (Scheme.Modules.pullbackUnitIso (L.mulRight t x)).trans
    (Scheme.Modules.pullbackUnitIso (pullback.fst f t)).symm

end GoodReductionJacobian.RelativeGroupLaw

end
