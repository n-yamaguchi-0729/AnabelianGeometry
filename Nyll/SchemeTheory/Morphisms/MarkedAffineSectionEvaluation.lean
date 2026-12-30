/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.Morphisms.AppLECongr

/-! # Evaluation at the original sections of a marked affine chart -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AlgebraicGeometry

/-- The marking in the affine equations is the actual map of sections
induced by the given section, with its original scalar ring. -/
def affineMarkedSectionEvaluation
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of R)) (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _)
    (U : X.Opens) (hU : ⊤ ≤ σ ⁻¹ᵁ U) :
    let : Algebra R Γ(X, U) := algebraOfHom c U
    Γ(X, U) →ₐ[R] R := by
  intro sectionAlgebra
  let γ := Scheme.ΓSpecIso (CommRingCat.of R)
  refine { toRingHom := (σ.appLE U ⊤ hU ≫ γ.hom).hom, commutes' := fun r => ?_ }
  have hSection : c.appLE ⊤ U (c.opens_le_preimage_top U) ≫ σ.appLE U ⊤ hU = 𝟙 _ := by
    let identity : Spec (.of R) ⟶ Spec (.of R) := 𝟙 _
    have hc := Scheme.Hom.appLE_comp_appLE σ c ⊤ U ⊤ (c.opens_le_preimage_top U) hU
    refine hc.trans ((Scheme.Hom.appLE_congr_hom hσ ⊤ ⊤
      ((σ ≫ c).opens_le_preimage_top ⊤) (identity.opens_le_preimage_top ⊤)).trans ?_)
    exact (Scheme.Hom.appLE_top_eq_appTop identity).trans
      (Scheme.Hom.id_appTop (X := Spec (.of R)))
  have hComp : (γ.inv ≫ c.appLE ⊤ U (c.opens_le_preimage_top U)) ≫
      (σ.appLE U ⊤ hU ≫ γ.hom) = 𝟙 (CommRingCat.of R) := by
    rw [Category.assoc, ← Category.assoc (c.appLE ⊤ U (c.opens_le_preimage_top U)),
      hSection, Category.id_comp, Iso.inv_hom_id]
  exact congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of R => f r) hComp

@[simp] theorem affineMarkedSectionEvaluation_apply
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of R)) (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _)
    (U : X.Opens) (hU : ⊤ ≤ σ ⁻¹ᵁ U) (a : Γ(X, U)) :
    affineMarkedSectionEvaluation c σ hσ U hU a =
      (σ.appLE U ⊤ hU ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) a := rfl

/-- The algebra homomorphism associated to the actual marked section
specializes along the specified square of section morphisms. -/
theorem affineMarkedSectionEvaluation_baseChange
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} (c : X ⟶ Spec (.of R)) (d : Y ⟶ Spec (.of S))
    (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _)
    (τ : Spec (.of S) ⟶ Y) (hτ : τ ≫ d = 𝟙 _)
    (φ : Y ⟶ X) (hSquare : τ ≫ φ = Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ σ)
    (U : X.Opens) (V : Y.Opens) (hV : V ≤ φ ⁻¹ᵁ U)
    (hσU : ⊤ ≤ σ ⁻¹ᵁ U) (hτV : ⊤ ≤ τ ⁻¹ᵁ V) (a : Γ(X, U)) :
    affineMarkedSectionEvaluation d τ hτ V hτV (φ.appLE U V hV a) =
      algebraMap R S (affineMarkedSectionEvaluation c σ hσ U hσU a) := by
  let f := CommRingCat.ofHom (algebraMap R S)
  let ι := Spec.map f
  let hι := ι.opens_le_preimage_top ⊤
  let hLeft := hτV.trans ((TopologicalSpace.Opens.map τ.base).map (homOfLE hV)).le
  let hRight := hι.trans ((TopologicalSpace.Opens.map ι.base).map (homOfLE hσU)).le
  have hCat : φ.appLE U V hV ≫ τ.appLE V ⊤ hτV = σ.appLE U ⊤ hσU ≫ ι.appTop := by
    calc
      φ.appLE U V hV ≫ τ.appLE V ⊤ hτV = (τ ≫ φ).appLE U ⊤ hLeft :=
        Scheme.Hom.appLE_comp_appLE τ φ U V ⊤ hV hτV
      _ = (ι ≫ σ).appLE U ⊤ hRight :=
        Scheme.Hom.appLE_congr_hom hSquare U ⊤ hLeft hRight
      _ = σ.appLE U ⊤ hσU ≫ ι.appLE ⊤ ⊤ hι :=
        (Scheme.Hom.appLE_comp_appLE ι σ U ⊤ ⊤ hσU hι).symm
      _ = σ.appLE U ⊤ hσU ≫ ι.appTop :=
        congrArg (σ.appLE U ⊤ hσU ≫ ·) (Scheme.Hom.appLE_top_eq_appTop ι)
  let γR := Scheme.ΓSpecIso (CommRingCat.of R)
  let γS := Scheme.ΓSpecIso (CommRingCat.of S)
  have hEval : φ.appLE U V hV ≫ (τ.appLE V ⊤ hτV ≫ γS.hom) =
      (σ.appLE U ⊤ hσU ≫ γR.hom) ≫ f := by
    rw [← Category.assoc, hCat, Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc]
  rw [affineMarkedSectionEvaluation_apply, affineMarkedSectionEvaluation_apply]
  exact congrArg (fun k : Γ(X, U) ⟶ CommRingCat.of S => k a) hEval

end AlgebraicGeometry
