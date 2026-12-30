/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf

import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.BasicOpenUnionSections
import StacksFrontier.AlgebraicGeometry.LimitDescentGlueing.Glueing

/-! # Coordinates from open immersion restrictions

Evaluate the chart isomorphism on the inverse image. To recover coordinates
on the original open, conjugate this equivalence by the restriction
equivalences between equal opens. The resulting maps are written out
explicitly for section calculations in divisor modules.
-/

@[expose] public section

universe u

open CategoryTheory Opposite TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

namespace FrameBridge

variable (U : X.Opens)

/-- Restriction to an open subscheme via its functor on opens. -/
def restrictFunctor' : X.Modules ⥤ (U : Scheme.{u}).Modules :=
  SheafOfModules.pushforward (F := U.ι.opensFunctor) (show
    (U : Scheme.{u}).ringCatSheaf ⟶
      (U.ι.opensFunctor.sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology (U : Scheme.{u})) (Opens.grothendieckTopology X)).obj
          X.ringCatSheaf from ⟨𝟙 _⟩)

lemma restrictFunctor'_eq : restrictFunctor' U = Modules.restrictFunctor U.ι := by
  unfold restrictFunctor' Modules.restrictFunctor
  congr 2
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  change 𝟙 _ = (forget₂ CommRingCat RingCat).map (U.ι.appIso W.unop).inv
  rw [Scheme.Opens.ι_appIso]; rfl

/-- The comparison between restriction and pullback. -/
def restrictFunctor'IsoPullback : restrictFunctor' U ≅ Modules.pullback U.ι :=
  (eqToIso (restrictFunctor'_eq U)).trans (restrictFunctorIsoPullback U.ι)

end FrameBridge

namespace LocalTrivialization

variable (M : X.Modules)

/-- Restrict a module section. -/
abbrev rM {V W : X.Opens} (h : V ≤ W) : Γ(M, W) → Γ(M, V) :=
  M.presheaf.map (homOfLE h).op

/-- Restrict a function. -/
abbrev rO {V W : X.Opens} (h : V ≤ W) : Γ(X, W) → Γ(X, V) :=
  X.presheaf.map (homOfLE h).op

theorem rM_rM {V₁ V₂ V₃ : X.Opens} (h₂₁ : V₂ ≤ V₁) (h₃₂ : V₃ ≤ V₂) (y : Γ(M, V₁)) :
    rM M h₃₂ (rM M h₂₁ y) = rM M (h₃₂.trans h₂₁) y :=
  (PresheafOfModules.map_comp_apply M.val (homOfLE h₂₁).op (homOfLE h₃₂).op y).symm

theorem rM_self {V : X.Opens} (h : V ≤ V) (y : Γ(M, V)) : rM M h y = y :=
  ConcreteCategory.congr_hom (M.presheaf.map_id (op V)) y

theorem rM_smul {V W : X.Opens} (h : V ≤ W) (g : Γ(X, W)) (y : Γ(M, W)) :
    rM M h (g • y) = rO h g • rM M h y :=
  M.map_smul (homOfLE h) g y

/-- Restriction across an equality of opens is reversible. -/
def sectionsAtEqualOpens {A B : X.Opens} (h : A = B) : Γ(M, A) ≃ Γ(M, B) where
  toFun := rM M h.ge
  invFun := rM M h.le
  left_inv m := (rM_rM M h.ge h.le m).trans (rM_self M le_rfl m)
  right_inv m := (rM_rM M h.le h.ge m).trans (rM_self M le_rfl m)

section Transport

variable (V : X.Opens) (e : M.restrict V.ι ≅ SheafOfModules.unit V.toScheme.ringCatSheaf)

theorem hat_eq {W : X.Opens} (hWV : W ≤ V) : V.ι ''ᵁ V.ι ⁻¹ᵁ W = W :=
  AlgebraicGeometry.image_preimage_ι hWV

theorem le_hat {W : X.Opens} (hWV : W ≤ V) : W ≤ V.ι ''ᵁ V.ι ⁻¹ᵁ W := (hat_eq V hWV).ge
theorem hat_le {W : X.Opens} (hWV : W ≤ V) : V.ι ''ᵁ V.ι ⁻¹ᵁ W ≤ W := (hat_eq V hWV).le

/-- Forget scalar structure after evaluating the given isomorphism. -/
def chartEquiv (W : X.Opens) :
    Γ(M, V.ι ''ᵁ V.ι ⁻¹ᵁ W) ≃ Γ(X, V.ι ''ᵁ V.ι ⁻¹ᵁ W) :=
  ((PresheafOfModules.evaluation _ (op (V.ι ⁻¹ᵁ W))).mapIso
    ((SheafOfModules.forget _).mapIso e)).toLinearEquiv.toEquiv

/-- Apply the frame on an open of the restricted scheme. -/
def eApp (W : X.Opens) (m : Γ(M, V.ι ''ᵁ V.ι ⁻¹ᵁ W)) : Γ(X, V.ι ''ᵁ V.ι ⁻¹ᵁ W) :=
  (e.hom.app (V.ι ⁻¹ᵁ W)).hom m

/-- Apply the inverse frame on an open of the restricted scheme. -/
def eInv (W : X.Opens) (a : Γ(X, V.ι ''ᵁ V.ι ⁻¹ᵁ W)) : Γ(M, V.ι ''ᵁ V.ι ⁻¹ᵁ W) :=
  (chartEquiv M V e W).symm a

theorem eInv_eApp (W : X.Opens) (m : Γ(M, V.ι ''ᵁ V.ι ⁻¹ᵁ W)) : eInv M V e W (eApp M V e W m) =
    m :=
  (chartEquiv M V e W).symm_apply_apply m

theorem eApp_eInv (W : X.Opens) (a : Γ(X, V.ι ''ᵁ V.ι ⁻¹ᵁ W)) : eApp M V e W (eInv M V e W a) =
    a :=
  (chartEquiv M V e W).apply_symm_apply a

theorem eApp_zero (W : X.Opens) : eApp M V e W 0 = 0 :=
  map_zero (e.hom.app (V.ι ⁻¹ᵁ W)).hom

theorem eApp_injective (W : X.Opens) : Function.Injective (eApp M V e W) :=
  (chartEquiv M V e W).injective

theorem restrict_smul_eq (W' : V.toScheme.Opens) (b : Γ(V.toScheme, W')) (m : Γ(M.restrict V.ι,
    W')) :
    (HSMul.hSMul (α := Γ(V.toScheme, W')) (β := Γ(M.restrict V.ι, W')) b m : Γ(M, V.ι ''ᵁ W'))
      = HSMul.hSMul (α := Γ(X, V.ι ''ᵁ W')) (β := Γ(M, V.ι ''ᵁ W')) ((Scheme.Hom.appIso V.ι
        W').inv b) m := rfl

theorem eApp_smul (W : X.Opens) (a : Γ(X, V.ι ''ᵁ V.ι ⁻¹ᵁ W)) (m : Γ(M, V.ι ''ᵁ V.ι ⁻¹ᵁ W)) :
    eApp M V e W (a • m) = a * eApp M V e W m := by
  have action := restrict_smul_eq M V (V.ι ⁻¹ᵁ W) a m
  rw [Scheme.Opens.ι_appIso] at action
  exact (congrArg (eApp M V e W) action.symm).trans (e.hom.app_smul (U := V.ι ⁻¹ᵁ W) a m)

omit M e in
theorem unit_map_eq {W₁' W₂' : V.toScheme.Opens} (i : W₂' ⟶ W₁') (a : Γ(X, V.ι ''ᵁ W₁')) :
    ((Scheme.Modules.presheaf (SheafOfModules.unit V.toScheme.ringCatSheaf)).map i.op) a
      = (X.presheaf.map ((Scheme.Hom.opensFunctor V.ι).map i).op).hom a := rfl

theorem eApp_res {W₁ W₂ : X.Opens} (h : W₂ ≤ W₁) (m : Γ(M, V.ι ''ᵁ V.ι ⁻¹ᵁ W₁)) :
    eApp M V e W₂ (rM M (Scheme.Hom.image_mono V.ι (Scheme.Hom.preimage_mono V.ι h)) m)
      = rO (Scheme.Hom.image_mono V.ι (Scheme.Hom.preimage_mono V.ι h)) (eApp M V e W₁ m) :=
  PresheafOfModules.naturality_apply e.hom.val (homOfLE (V.ι.preimage_mono h)).op m

/-- Pass from the image of the preimage back to the prescribed subopen. -/
def transportedChart {W : X.Opens} (h : W ≤ V) : Γ(M, W) ≃ Γ(X, W) :=
  (sectionsAtEqualOpens M (hat_eq V h)).symm.trans
    ((chartEquiv M V e W).trans
      (sectionsAtEqualOpens (SheafOfModules.unit X.ringCatSheaf) (hat_eq V h)))

/-- Express a section in the chosen frame. -/
def ψ {W : X.Opens} (hWV : W ≤ V) (m : Γ(M, W)) : Γ(X, W) :=
  rO (le_hat V hWV) (eApp M V e W (rM M (hat_le V hWV) m))

/-- Recover a section from its coordinate in the frame. -/
def ψinv {W : X.Opens} (hWV : W ≤ V) (a : Γ(X, W)) : Γ(M, W) :=
  (transportedChart M V e hWV).symm a

theorem rM_roundtrip {W : X.Opens} (hWV : W ≤ V) (m : Γ(M, W)) : rM M (le_hat V hWV) (rM M
    (hat_le V hWV) m) = m :=
  (sectionsAtEqualOpens M (hat_eq V hWV)).apply_symm_apply m

theorem rM_roundtrip' {W : X.Opens} (hWV : W ≤ V) (m : Γ(M, V.ι ''ᵁ V.ι ⁻¹ᵁ W)) :
    rM M (hat_le V hWV) (rM M (le_hat V hWV) m) = m :=
  (sectionsAtEqualOpens M (hat_eq V hWV)).symm_apply_apply m

omit M e in
theorem rO_roundtrip {W : X.Opens} (hWV : W ≤ V) (a : Γ(X, W)) : rO (le_hat V hWV) (rO (hat_le V
    hWV) a) = a :=
  (sectionsAtEqualOpens (SheafOfModules.unit X.ringCatSheaf) (hat_eq V hWV)).apply_symm_apply a

omit M e in
theorem rO_roundtrip' {W : X.Opens} (hWV : W ≤ V) (a : Γ(X, V.ι ''ᵁ V.ι ⁻¹ᵁ W)) :
    rO (hat_le V hWV) (rO (le_hat V hWV) a) = a :=
  (sectionsAtEqualOpens (SheafOfModules.unit X.ringCatSheaf) (hat_eq V hWV)).symm_apply_apply a

theorem ψ_ψinv {W : X.Opens} (hWV : W ≤ V) (a : Γ(X, W)) : ψ M V e hWV (ψinv M V e hWV a) = a :=
  (transportedChart M V e hWV).apply_symm_apply a

theorem ψinv_ψ {W : X.Opens} (hWV : W ≤ V) (m : Γ(M, W)) : ψinv M V e hWV (ψ M V e hWV m) = m :=
  (transportedChart M V e hWV).symm_apply_apply m

theorem ψ_injective {W : X.Opens} (hWV : W ≤ V) : Function.Injective (ψ M V e hWV) :=
  (transportedChart M V e hWV).injective

theorem ψ_zero {W : X.Opens} (hWV : W ≤ V) : ψ M V e hWV 0 = 0 := by
  let f := M.presheaf.map (homOfLE (hat_le V hWV)).op
  let g := (X.presheaf.map (homOfLE (le_hat V hWV)).op).hom
  exact (congrArg (fun x => g (eApp M V e W x)) (map_zero f.hom)).trans
    ((congrArg g (eApp_zero M V e W)).trans (map_zero g))

theorem ψ_smul {W : X.Opens} (hWV : W ≤ V) (a : Γ(X, W)) (m : Γ(M, W)) :
    ψ M V e hWV (a • m) = a * ψ M V e hWV m := by
  let f := (X.presheaf.map (homOfLE (le_hat V hWV)).op).hom
  unfold ψ
  rw [rM_smul, eApp_smul]
  exact (map_mul f (rO (hat_le V hWV) a) (eApp M V e W (rM M (hat_le V hWV) m))).trans
    (congrArg (· * ψ M V e hWV m) (rO_roundtrip V hWV a))

theorem ψ_res {W₁ W₂ : X.Opens} (h₁ : W₁ ≤ V) (h : W₂ ≤ W₁) (m : Γ(M, W₁)) :
    ψ M V e (h.trans h₁) (rM M h m) = rO h (ψ M V e h₁ m) := by
  let k := V.ι.image_mono (V.ι.preimage_mono h)
  have square : rM M (hat_le V (h.trans h₁)) (rM M h m) =
      rM M k (rM M (hat_le V h₁) m) :=
    (rM_rM M h (hat_le V (h.trans h₁)) m).trans (rM_rM M (hat_le V h₁) k m).symm
  unfold ψ
  rw [square, eApp_res M V e h]
  unfold rO
  rw [Stacks.AlgebraicGeometry.BasicOpenUnion.resO_resO,
    Stacks.AlgebraicGeometry.BasicOpenUnion.resO_resO]

end Transport

end LocalTrivialization
end AlgebraicGeometry.Scheme.Modules
end
