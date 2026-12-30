/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
import StacksFrontier.AlgebraicGeometry.PullbackSections.Affine

/-!
# Extended sections of an invertible module and pullback

For an affine open with affine inverse image, extending sections of an invertible
module gives the sections of its pullback, with the prescribed unit formula.
-/

@[expose] public section

universe u

open CategoryTheory TensorProduct Opposite
open scoped ChangeOfRings

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

theorem exists_baseChange_sections_linearEquiv_pullback
    {X Z : Scheme.{u}} (p : Z ⟶ X) {L : X.Modules} (hL : Scheme.Modules.IsInvertible L)
    (U : X.Opens) (hU : IsAffineOpen U) (hpU : IsAffineOpen (p ⁻¹ᵁ U)) :
    letI := (p.app U).hom.toAlgebra
    ∃ β : Γ(Z, p ⁻¹ᵁ U) ⊗[Γ(X, U)] Γ(L, U) ≃ₗ[Γ(Z, p ⁻¹ᵁ U)] Γ((Scheme.Modules.pullback p).obj L, p
        ⁻¹ᵁ U),
      ∀ s : Γ(L, U), β (1 ⊗ₜ s) = (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app L).app
          U) s := by
  have : L.IsQuasicoherent := L.isQuasicoherent_of_locallyTrivial hL.exists_trivialization
  let N := (Scheme.Modules.pullback p).obj L
  let P := ModuleCat.of Γ(X, U) Γ(L, U)
  let Q := ModuleCat.of Γ(Z, p ⁻¹ᵁ U) Γ(N, p ⁻¹ᵁ U)
  have comparison : ∃ e : (ModuleCat.extendScalars (p.app U).hom).obj P ≅ Q,
      ∀ s : P, e.hom ((1 : Γ(Z, p ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U), (p.app U).hom] s) =
        (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app L).app U) s := by
    rw [← Scheme.Hom.appLE_eq_app p (U := U)]
    refine ⟨AlgebraicGeometry.affinePullbackSectionsBaseChangeIso p L hU hpU le_rfl, fun s => ?_⟩
    rw [AlgebraicGeometry.affinePullbackSectionsBaseChangeIso_one_tmul]
    let t : Γ(N, p ⁻¹ᵁ U) := ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app L).app U s
    change N.presheaf.map (homOfLE le_rfl).op t = t
    have h : N.presheaf.map (homOfLE (le_refl (p ⁻¹ᵁ U))).op = 𝟙 _ :=
      (N.presheaf.congr_map (Subsingleton.elim _ _)).trans
        (N.presheaf.map_id (op (p ⁻¹ᵁ U)))
    exact ConcreteCategory.congr_hom h t
  obtain ⟨e, he⟩ := comparison
  exact ⟨e.toLinearEquiv, he⟩

end AlgebraicGeometry.Scheme.Modules.IsInvertible
