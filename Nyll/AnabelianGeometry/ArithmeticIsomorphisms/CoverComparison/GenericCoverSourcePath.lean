/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.AlignedAmbientArithmeticComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison

/-! # Projection of the same closure path in a covering square -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

/-- For a literal coefficient square the same geometric-source
isomorphism gives both paths and commutes with the two group maps. -/
theorem genericCoverSourcePath_square
    {U V X Y : Scheme.{u}} (p : U ⟶ X) (q : V ⟶ Y) (v : Y ⟶ X) (w : V ⟶ U)
    (hSquare : w ≫ p = q ≫ v)
    {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
    (e : Spec (.of Λ) ≅ Spec (.of Ω)) (h : e.hom ≫ x = y ≫ w)
    (x₀ : Spec (.of Ω) ⟶ X) (y₀ : Spec (.of Λ) ⟶ Y)
    (hx : x ≫ p = x₀) (hy : y ≫ q = y₀)
    (h₀ : e.hom ≫ x₀ = y₀ ≫ v) :
    let t := (fiberSourceIso x e ≪≫ eqToIso (congrArg fiber h)).symm
    let t₀ := (fiberSourceIso x₀ e ≪≫ eqToIso (congrArg fiber h₀)).symm
    ∀ z : π₁ᵉᵗ(y),
      t₀.conjAut (fundamentalGroupHom v y₀ (pointedFundamentalGroupHom q y y₀ hy z)) =
        pointedFundamentalGroupHom p x x₀ hx (t.conjAut (fundamentalGroupHom w y z)) := by
  subst x₀
  subst y₀
  intro t t₀ z
  let s := fiberSourceIso x e ≪≫ eqToIso (congrArg fiber h)
  let hcp : (y ≫ q) ≫ v = (y ≫ w) ≫ p := by
    rw [Category.assoc, Category.assoc, hSquare]
  let hp : e.hom ≫ (x ≫ p) = (y ≫ w) ≫ p := h₀.trans hcp
  let d := eqToIso (congrArg fiber hcp)
  let s₀ := fiberSourceIso (x ≫ p) e ≪≫ eqToIso (congrArg fiber h₀)
  have hs : fiberSourceIso (x ≫ p) e ≪≫ eqToIso (congrArg fiber hp) = s₀ ≪≫ d := by
    change _ = (fiberSourceIso (x ≫ p) e ≪≫ _) ≪≫ _
    rw [Iso.trans_assoc, eqToIso_trans]
  have hNat := fundamentalGroupHom_source_path_conj p x (y ≫ w) e h hp
    (t.conjAut (fundamentalGroupHom w y z))
  rw [hs, Iso.trans_conjAut] at hNat
  have hInv : s.conjAut (t.conjAut (fundamentalGroupHom w y z)) = fundamentalGroupHom w y z :=
    s.conjAut.apply_symm_apply _
  change d.conjAut (s₀.conjAut (fundamentalGroupHom p x
    (t.conjAut (fundamentalGroupHom w y z)))) = _ at hNat
  rw [hInv] at hNat
  have hGeom := conjugation_fundamentalGroupHom_commuting_square
    q p w v hSquare y z
  apply s₀.conjAut.injective
  rw [pointedFundamentalGroupHom_apply, pointedFundamentalGroupHom_apply]
  change s₀.conjAut (s₀.conjAut.symm (fundamentalGroupHom v (y ≫ q)
    (fundamentalGroupHom q y z))) = _
  rw [s₀.conjAut.apply_symm_apply]
  exact d.conjAut.injective (hGeom.trans hNat.symm)

end AnabelianGeometry.ArithmeticIsomorphisms
