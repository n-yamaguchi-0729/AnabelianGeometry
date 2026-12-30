/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedNativeParameterChartTransport
public import Nyll.SchemeTheory.Morphisms.AffineChartPullback

/-! # The residue map of sections in the native scalar square -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AnabelianGeometry.WeightFiltration

/-- The canonical comparison of native and direct affine charts commutes
with the actual scalar restriction on sections as algebra homomorphisms. -/
theorem markedNativeResidueAlgHom_apply
    {A k : Type} [CommRing A] [Field k] [Algebra A k]
    {XA YA Xk Yk : Scheme}
    (cA : XA ⟶ Spec (.of A)) (dA : YA ⟶ Spec (.of A))
    (c : Xk ⟶ Spec (.of k)) (d : Yk ⟶ Spec (.of k))
    (Eₐ : YA ⟶ XA) (Eₖ : Yk ⟶ Xk) (r : Xk ⟶ XA) (s : Yk ⟶ YA)
    (hSq : Eₖ ≫ r = s ≫ Eₐ)
    (hr : r ≫ cA = c ≫ Spec.algebraMap A k) (hs : s ≫ dA = d ≫ Spec.algebraMap A k)
    (U : XA.Opens) (V : YA.Opens) (Uₛ : Xk.Opens) (Vₛ : Yk.Opens)
    (hEA : V ≤ Eₐ ⁻¹ᵁ U) (hEQ : Vₛ ≤ Eₖ ⁻¹ᵁ Uₛ)
    (hD : Uₛ ≤ r ⁻¹ᵁ U) (hN : Vₛ ≤ s ⁻¹ᵁ V) :
    let _ : Algebra A Γ(XA, U) := algebraOfHom cA U
    let _ : Algebra A Γ(YA, V) := algebraOfHom dA V
    let _ : Algebra k Γ(Xk, Uₛ) := algebraOfHom c Uₛ
    let _ : Algebra k Γ(Yk, Vₛ) := algebraOfHom d Vₛ
    ∀ (eA : Γ(XA, U) ≃ₐ[A] Γ(YA, V)) (eQ : Γ(Xk, Uₛ) ≃ₐ[k] Γ(Yk, Vₛ)),
      (∀ z, eA z = Eₐ.appLE U V hEA z) →
      (∀ z, eQ z = Eₖ.appLE Uₛ Vₛ hEQ z) →
    let F := affineChartPullbackAlgHom cA c r hr U Uₛ hD
    let G := affineChartPullbackAlgHom dA d s hs V Vₛ hN
    ∀ z : Γ(XA, U), G (eA z) = eQ (F z) := by
  intro algU algV algUs algVs eA eQ hEAVal hEQVal F G z
  change s.appLE V Vₛ hN (eA z) = eQ (r.appLE U Uₛ hD z)
  rw [hEAVal, hEQVal]
  exact markedChart_residueSquare Eₐ Eₖ r s hSq U V Uₛ Vₛ hEA hEQ hD hN z

end AnabelianGeometry.WeightFiltration
