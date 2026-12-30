/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.SchemeTheory.Modules.Sections.IhomSections
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleCoeffIdealLeIdealZeroSchemeIdealEq
public import Nyll.SchemeTheory.Sheaves.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleIsoLocallySurjective
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.OfUnitSectionSectionDualApp

/-! # The image of the dual map of a regular section -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory.Limits

private theorem vanishesOn {X : Scheme.{u}} {M : X.Modules} (g : M ⟶ 𝟙_ X.Modules)
    (I : X.IdealSheafData) (P : X.Modules) (r : 𝟙_ X.Modules ⟶ P)
    (zero : I.moduleι ≫ r = 0) (U : X.Opens)
    (eq : Set.range (I.moduleι.app U) = Set.range (g.app U)) (b : Γ(M, U)) :
    (g ≫ r).app U b = 0 := by
  obtain ⟨v, hv⟩ := show g.app U b ∈ Set.range (I.moduleι.app U) from
    eq.symm ▸ Set.mem_range_self b
  change r.app U (g.app U b) = 0
  rw [← hv]
  change (I.moduleι ≫ r).app U v = 0
  rw [zero]
  rfl

private theorem localZero {X : Scheme.{u}} {N P : X.Modules} (g : N ⟶ P)
    (locality : ∀ (W : X.Opens) (x : X), x ∈ W →
      ∃ V : X.Opens, V ≤ W ∧ x ∈ V ∧ ∀ b : Γ(N, V), g.app V b = 0) : g = 0 := by
  apply hom_ext
  intro W
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro t
  change g.app W t = 0
  apply TopCat.Presheaf.IsSheaf.section_ext P.isSheaf (U := Opposite.op W)
  intro x hx
  obtain ⟨V, sub, hv, vanish⟩ := locality W x hx
  refine ⟨V, sub, hv, ?_⟩
  rw [map_zero]
  exact (NatTrans.naturality_apply g.mapPresheaf (homOfLE sub).op t).symm.trans (vanish _)

private theorem vanishes {X : Scheme.{u}} {M : X.Modules} (hM : IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ M) (I : X.IdealSheafData) (P : X.Modules) (r : 𝟙_ X.Modules ⟶ P)
    (zero : I.moduleι ≫ r = 0)
    (image : ∀ V : X.affineOpens,
      (M.restrict V.val.ι ≅ 𝟙_ (V.val : Scheme.{u}).Modules) →
      Set.range (I.moduleι.app V.val) = Set.range ((sectionDual s).app V.val)) :
    sectionDual s ≫ r = 0 := by
  apply localZero
  intro W x hx
  obtain ⟨V, hv, sub, ⟨τ⟩⟩ := hM.exists_restrict_iso hx
  exact ⟨V.val, sub, hv, vanishesOn (sectionDual s) I P r zero V.val (image V τ)⟩

theorem IsInvertible.exists_dual_iso_module_zeroSchemeIdeal
    {X : Scheme.{u}} {M : X.Modules} (hM : IsInvertible M) (s : 𝟙_ X.Modules ⟶ M)
    (hZ : (zeroSchemeIdeal s).IsInvertible) :
    ∃ ψ : Modules.tensorDual M ≅ (zeroSchemeIdeal s).module,
      ψ.hom ≫ (zeroSchemeIdeal s).moduleι = sectionDual s := by
  let I := zeroSchemeIdeal s
  have image (V : X.affineOpens) (τ : M.restrict V.val.ι ≅ 𝟙_ (V.val : Scheme.{u}).Modules) :
      Set.range (I.moduleι.app V.val) = Set.range ((sectionDual s).app V.val) := by
    rw [(I.range_moduleIota_app_and_injective V).1]
    change ((zeroSchemeIdeal s).ideal V : Set Γ(X, V.val)) = _
    rw [((hM.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq s).2 V τ).2]
    exact Set.ext fun x => mem_coeffIdeal_iff_dual_image s V.val x
  let P : X.Modules := (SheafOfModules.pushforward I.subschemeι.toRingCatSheafHom).obj
    (SheafOfModules.unit I.subscheme.ringCatSheaf)
  let r : 𝟙_ X.Modules ⟶ P := I.subschemeι.unitToPushforwardUnit
  have zero : I.moduleι ≫ r = 0 :=
    kernel.condition (C := SheafOfModules X.ringCatSheaf) I.subschemeι.unitToPushforwardUnit
  have killed := vanishes hM s I P r zero image
  let f : Modules.tensorDual M ⟶ I.module :=
    kernel.lift (C := SheafOfModules X.ringCatSheaf) r (sectionDual s) killed
  have fac : f ≫ I.moduleι = sectionDual s :=
    kernel.lift_ι (C := SheafOfModules X.ringCatSheaf) r (sectionDual s) killed
  have : IsIso f := by
    apply hM.dual.1.isIso_of_locallySurjective hZ.isInvertible_module
    intro U y x hx
    obtain ⟨V, hv, sub, ⟨τ⟩⟩ := hM.exists_restrict_iso hx
    let z := I.module.presheaf.map (homOfLE sub).op y
    have hit : I.moduleι.app V.val z ∈ Set.range ((sectionDual s).app V.val) := by
      rw [← image V τ]
      exact ⟨z, rfl⟩
    obtain ⟨t, ht⟩ := hit
    refine ⟨V.val, sub, hv, t, (I.range_moduleIota_app_and_injective V).2 ?_⟩
    change (f ≫ I.moduleι).app V.val t = _
    rw [fac]
    exact ht
  exact ⟨asIso f, fac⟩

end AlgebraicGeometry.Scheme.Modules
