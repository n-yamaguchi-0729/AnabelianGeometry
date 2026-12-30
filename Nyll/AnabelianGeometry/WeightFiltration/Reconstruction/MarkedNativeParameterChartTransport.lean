/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleChartNativeScalarIso
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralMarkedDeltaActualGeometry
public import Nyll.SchemeTheory.Morphisms.AppLECongr

/-! # The generator presentation and closed restriction on the native pole chart -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace AnabelianGeometry.WeightFiltration

/-- Changing the presentation by the actual scalar chart equivalence
retains both the generators and the defining relations. -/
theorem markedChart_presentation_of_algEquiv
    {A B C I : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    (e : B ≃ₐ[A] C) (a : I → B)
    (hSurj : Function.Surjective (aeval a : MvPolynomial I A →ₐ[A] B)) :
    Function.Surjective (aeval (e ∘ a) : MvPolynomial I A →ₐ[A] C) ∧
      RingHom.ker (aeval (e ∘ a) : MvPolynomial I A →ₐ[A] C).toRingHom =
        RingHom.ker (aeval a : MvPolynomial I A →ₐ[A] B).toRingHom := by
  have h : e.toAlgHom.comp (aeval a) = aeval (e ∘ a) :=
    MvPolynomial.comp_aeval (f := a) e.toAlgHom
  rw [← h]
  exact ⟨e.surjective.comp hSurj, RingHom.ker_comp_of_injective _ e.injective⟩

/-- The same local function reduces through either chart in the exact
Cartesian coefficient square. -/
theorem markedChart_residueSquare
    {X Y Z W : Scheme} (eA : Y ⟶ X) (eQ : W ⟶ Z)
    (rD : Z ⟶ X) (rN : W ⟶ Y)
    (hSq : eQ ≫ rD = rN ≫ eA)
    (U : X.Opens) (V : Y.Opens) (Uₛ : Z.Opens) (Vₛ : W.Opens)
    (hEA : V ≤ eA ⁻¹ᵁ U) (hEQ : Vₛ ≤ eQ ⁻¹ᵁ Uₛ)
    (hD : Uₛ ≤ rD ⁻¹ᵁ U) (hN : Vₛ ≤ rN ⁻¹ᵁ V) (z : Γ(X, U)) :
    rN.appLE V Vₛ hN (eA.appLE U V hEA z) =
      eQ.appLE Uₛ Vₛ hEQ (rD.appLE U Uₛ hD z) := by
  have hLeft := Scheme.Hom.appLE_comp_appLE rN eA U V Vₛ hEA hN
  have hRight := Scheme.Hom.appLE_comp_appLE eQ rD U Uₛ Vₛ hD hEQ
  have h := hLeft.trans
    ((Scheme.Hom.appLE_congr_hom hSq.symm U Vₛ _ _).trans hRight.symm)
  exact congrArg (fun f : Γ(X, U) ⟶ Γ(W, Vₛ) => f z) h

end AnabelianGeometry.WeightFiltration
