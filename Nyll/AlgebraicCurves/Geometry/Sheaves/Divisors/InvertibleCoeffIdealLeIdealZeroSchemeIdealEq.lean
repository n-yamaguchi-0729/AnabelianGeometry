/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.Topology.Sheaves.Glueing.OModule

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
public import Nyll.SchemeTheory.Modules.Sections.IhomSections
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeProperties
public import StacksFrontier.AlgebraicGeometry.ModuleDescent.InvertibleInput
public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Restrict

/-! # The evaluation ideal of a section of an invertible sheaf -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Stacks.AlgebraicGeometry.ModuleHomGlue

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq.ZeroSchemeLoc

variable {X : Scheme.{u}} {M : X.Modules} {U W : X.Opens}

theorem unit_map_one {V : X.Opens} (i : V ⟶ U) :
    (𝟙_ X.Modules).presheaf.map i.op (toUnitSection U 1) = toUnitSection V 1 :=
  map_unitSection i

theorem image (h : W ≤ U) : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W :=
  image_preimage_eq_self U.ι (h.trans U.ι_image_top.ge)

/-- Express the form with values in the restricted tensor unit. -/
def dualMap (φ : LocalDual M U) : M.restrict U.ι ⟶ (𝟙_ X.Modules).restrict U.ι :=
  φ ≫ (restrictUnitIso' U.ι).inv

/-- Local evaluation in regular function coordinates. -/
def tX (φ : LocalDual M U) (h : W ≤ U) (m : Γ(M, W)) : Γ(X, W) :=
  localApp U.ι (dualMap φ) (image h) m

theorem tX_smul (φ : LocalDual M U) (h : W ≤ U) (a : Γ(X, W)) (m : Γ(M, W)) :
    tX φ h (a • m) = a * tX φ h m :=
  localApp_smul U.ι (dualMap φ) (image h) a m

/-- Linear evaluation along a local dual section. -/
def linearCoordinate (φ : LocalDual M U) (h : W ≤ U) : Γ(M, W) →ₗ[Γ(X, W)] Γ(X, W) where
  toFun := tX φ h
  map_add' := (localApp U.ι (dualMap φ) (image h)).hom.map_add
  map_smul' := tX_smul φ h

theorem bijective_image (e : M.restrict U.ι ≅ 𝟙_ U.toScheme.Modules)
    {V : U.toScheme.Opens} (eq : U.ι ''ᵁ V = W) :
    Function.Bijective (localApp U.ι (dualMap e.hom) eq) := by
  subst W
  exact ConcreteCategory.bijective_of_isIso ((e ≪≫ (restrictUnitIso' U.ι).symm).hom.app V)

/-- Coordinates associated to a local trivialization. -/
def coordinateEquiv (e : M.restrict U.ι ≅ 𝟙_ U.toScheme.Modules) (h : W ≤ U) :
    Γ(M, W) ≃ₗ[Γ(X, W)] Γ(X, W) :=
  LinearEquiv.ofBijective (linearCoordinate e.hom h) (bijective_image e (image h))

theorem coord_smul_gen (e : M.restrict U.ι ≅ 𝟙_ U.toScheme.Modules)
    (V : U.toScheme.Opens) (m : Γ(M, U.ι ''ᵁ V)) :
    (show Γ(X, U.ι ''ᵁ V) from ofUnitSection V (e.hom.app V m)) •
      (show Γ(M, U.ι ''ᵁ V) from e.inv.app V (toUnitSection V 1)) = m := by
  let r := ofUnitSection V (e.hom.app V m)
  have eq := Scheme.Modules.Hom.app_smul e.inv r (unitSection V)
  rw [smul_unitSection] at eq
  change e.inv.app V (e.hom.app V m) = ((U.ι.appIso V).inv.hom r) •
    (show Γ(M, U.ι ''ᵁ V) from e.inv.app V (unitSection V)) at eq
  rw [Scheme.Opens.ι_appIso] at eq
  exact eq.symm.trans (congrArg (fun a => Scheme.Modules.Hom.app a V m) e.hom_inv_id)

variable (s : 𝟙_ X.Modules ⟶ M)

/-- Restriction of the coefficient of a section. -/
def cX (φ : LocalDual M U) (h : W ≤ U) : Γ(X, W) :=
  X.presheaf.map (homOfLE h).op (coeff s U φ)

theorem coeff_eq_cX (φ : LocalDual M U) : coeff s U φ = cX s φ (le_refl U) :=
  (TopCat.Sheaf.map_homOfLE_op_refl_apply X.ringCatSheaf.obj le_rfl _).symm

theorem map_cX (φ : LocalDual M U) {V : X.Opens} (h : W ≤ U) (k : V ≤ W) :
    X.presheaf.map (homOfLE k).op (cX s φ h) = cX s φ (k.trans h) :=
  TopCat.Sheaf.map_homOfLE_op_map_homOfLE_op_apply X.ringCatSheaf.obj h k _

theorem tX_sApp (φ : LocalDual M U) (h : W ≤ U) :
    tX φ h (s.app W (toUnitSection W 1)) = cX s φ h := by
  have l := U.ι_image_top.ge
  have a := localApp_map U.ι (dualMap φ) (rfl : U.ι ''ᵁ ⊤ = U.ι ''ᵁ ⊤) (image h)
    (h.trans l) (sectionAt s (U.ι ''ᵁ ⊤))
  rw [sectionAt_res] at a
  refine a.trans ?_
  have eval : localApp U.ι (dualMap φ) (rfl : U.ι ''ᵁ ⊤ = U.ι ''ᵁ ⊤)
      (sectionAt s (U.ι ''ᵁ ⊤)) =
      (show Γ(𝟙_ X.Modules, U.ι ''ᵁ ⊤) from ofUnitSection ⊤ (φ.app ⊤ (restrictSection s U))) := by
    change (restrictUnitIso' U.ι).inv.app ⊤ (φ.app ⊤ (restrictSection s U)) = _
    rw [restrictUnitIso_inv_app_apply, Scheme.Opens.ι_appIso]
    rfl
  rw [eval]
  unfold cX coeff
  erw [Scheme.Opens.topIso_hom, ← CommRingCat.comp_apply, ← X.presheaf.map_comp]
  rfl

theorem eval_restricted (φ : LocalDual M U) :
    linearCoordinate φ (le_refl U) (M.presheaf.map (homOfLE le_top).op (sectionAt s ⊤)) =
      coeff s U φ := by
  rw [sectionAt_res]
  exact (tX_sApp s φ (le_refl U)).trans (coeff_eq_cX s φ).symm

end Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq.ZeroSchemeLoc
end AlgebraicCurves.Geometry.Sheaves.Proofs

namespace AlgebraicGeometry.Scheme.Modules

open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq.ZeroSchemeLoc

variable {X : Scheme.{u}} {M : X.Modules}

theorem IsInvertible.zeroIdealComparison (h : IsInvertible M) (s : 𝟙_ X.Modules ⟶ M) :
    let := h.stacksLine
    zeroSchemeIdeal s = AlgebraicGeometry.zeroScheme X M (sectionAt s ⊤) := by
  intro line
  apply zeroSchemeIdeal_eq_of_isLeast
  constructor
  · intro U
    rw [AlgebraicGeometry.zeroScheme_ideal]
    apply Ideal.span_le.mpr
    rintro _ ⟨φ, rfl⟩
    exact Ideal.subset_span ⟨linearCoordinate φ le_rfl, (eval_restricted s φ).symm⟩
  · intro J hJ
    choose U mem sub e using fun x : X => h.exists_restrict_iso (V := ⊤) (x := x) trivial
    apply Scheme.IdealSheafData.le_of_iSup_eq_top U
    · exact top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, mem x⟩
    · intro x
      obtain ⟨τ⟩ := e x
      rw [zeroScheme_ideal_of_trivialization X M _ (U x) (coordinateEquiv τ le_rfl)
        _ (eval_restricted s τ.hom)]
      exact (Ideal.span_singleton_le_iff_mem _).mpr
        (hJ (U x) (coeff_mem_coeffIdeal s _ τ.hom))

theorem IsInvertible.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq
    {X : Scheme.{u}} {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M) :
    (∀ V : X.affineOpens,
        Scheme.Modules.coeffIdeal s V.val ≤ (Scheme.Modules.zeroSchemeIdeal s).ideal V) ∧
    ∀ (U : X.affineOpens) (τ : M.restrict U.val.ι ≅ 𝟙_ (U.val : Scheme.{u}).Modules),
      (Scheme.Modules.zeroSchemeIdeal s).ideal U = Ideal.span {Scheme.Modules.coeff s U.val τ.hom} ∧
        (Scheme.Modules.zeroSchemeIdeal s).ideal U = Scheme.Modules.coeffIdeal s U.val := by
  have := hM.stacksLine
  have eq := hM.zeroIdealComparison s
  have inc : ∀ U : X.affineOpens, coeffIdeal s U.val ≤ (zeroSchemeIdeal s).ideal U := by
    intro U
    rw [eq, AlgebraicGeometry.zeroScheme_ideal]
    apply Ideal.span_le.mpr
    rintro _ ⟨φ, rfl⟩
    exact Ideal.subset_span ⟨linearCoordinate φ le_rfl, (eval_restricted s φ).symm⟩
  refine ⟨inc, fun U τ => ?_⟩
  have gen := congrArg (fun I : X.IdealSheafData => I.ideal U) eq
  have e := gen.trans (zeroScheme_ideal_of_trivialization X M _ U
    (coordinateEquiv τ le_rfl) _ (eval_restricted s τ.hom))
  exact ⟨e, le_antisymm (e.le.trans ((Ideal.span_singleton_le_iff_mem _).mpr
    (coeff_mem_coeffIdeal s _ τ.hom))) (inc U)⟩

end AlgebraicGeometry.Scheme.Modules
end
