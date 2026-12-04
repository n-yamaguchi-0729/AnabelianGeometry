/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionRightUnitor
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality

/-! # Radicands for a ratio of two actual Cartier sections -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory Scheme.Modules

namespace EtaleFundamentalGroups.Kummer

variable {X : Scheme.{u}} {L P Q : X.Modules} {n : ℕ}

/-- The root datum after deleting the supports of the two sections.
The inverse sections are the canonical Cartier trivializations. -/
def signedPowerTrivialization (β : L.tensorPow n ⊗ Q ≅ P)
    (sP : 𝟙_ X.Modules ≅ P) (sQ : 𝟙_ X.Modules ≅ Q) :
    L.tensorPow n ≅ 𝟙_ X.Modules :=
  (ρ_ (L.tensorPow n)).symm ≪≫ whiskerLeftIso (L.tensorPow n) sQ ≪≫ β ≪≫ sP.symm

/-- In the punctured chart the radicand is the ratio of the section
obtained by tensoring with the negative divisor section and the
positive divisor section. -/
theorem signedPowerTrivialization_radicand_smul (β : L.tensorPow n ⊗ Q ≅ P)
    (sP : 𝟙_ X.Modules ≅ P) (sQ : 𝟙_ X.Modules ≅ Q)
    {U : X.Opens} (t : Γ(L, U)) :
    let a := ofUnitSection U
      ((signedPowerTrivialization β sP sQ).hom.app U (tensorPowSection t n))
    β.hom.app U (tensorSections (tensorPowSection t n) (sQ.hom.app U (unitSection U))) =
      a • sP.hom.app U (unitSection U) := by
  intro a
  let z := tensorPowSection t n
  let p := sP.hom.app U (unitSection U)
  let q := sQ.hom.app U (unitSection U)
  let r := ρ_ (L.tensorPow n)
  let d := β.hom.app U (tensorSections z q)
  have hr : r.hom.app U (tensorSections z (unitSection U)) = z := by
    change (ρ_ (L.tensorPow n)).hom.app U
      (tensorSections (M := 𝟙_ X.Modules) z (1 : Γ(X, U))) = z
    exact (rightUnitor_hom_app_tensorSections (N := L.tensorPow n) z (1 : Γ(X, U))).trans
      (one_smul _ _)
  have hri : (ρ_ (L.tensorPow n)).inv.app U z = tensorSections z (unitSection U) := by
    have h := congrArg (fun k : L.tensorPow n ⊗ (𝟙_ X.Modules) ⟶
        L.tensorPow n ⊗ (𝟙_ X.Modules) => k.app U (tensorSections z (unitSection U)))
      r.hom_inv_id
    change r.inv.app U (r.hom.app U (tensorSections z (unitSection U))) =
      tensorSections z (unitSection U) at h
    rw [hr] at h
    exact h
  have ht :
      (signedPowerTrivialization β sP sQ).hom.app U z = sP.inv.app U d := by
    simp only [signedPowerTrivialization, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      Hom.comp_app, CategoryTheory.comp_apply, hri, whiskerLeft_app_tensorSections, q, d]
  have hau : a • unitSection U = sP.inv.app U d := by
    have hUnit := ofUnitSection_smul U a (unitSection U)
    change ofUnitSection U (a • unitSection U) = a * 1 at hUnit
    rw [mul_one] at hUnit
    have ha : a = ofUnitSection U (sP.inv.app U d) := congrArg (ofUnitSection U) ht
    exact hUnit.trans ha
  have hcancel : sP.hom.app U (sP.inv.app U d) = d := by
    exact congrArg (fun k : P ⟶ P => k.app U d) sP.inv_hom_id
  change d = a • p
  rw [← Hom.app_smul, hau, hcancel]

end EtaleFundamentalGroups.Kummer
