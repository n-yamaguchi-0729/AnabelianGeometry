/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
import Nyll.SchemeTheory.Modules.Quasicoherent.QuasicoherentAffineLocalization
import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial

/-! # Criteria for recovering a module from global sections

Use the affine quasicoherence criterion to recover the sheaf.
Naturality of the tilde counit detects maps from such a sheaf.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

theorem hom_ext_of_isIso_fromTildeGamma {R :
  CommRingCat.{u}}
    {M N : (Spec (.of R)).Modules} [IsIso (Scheme.Modules.fromTildeΓ M)] (φ ψ : M ⟶ N)
    (h : ∀ m : Γ(M, ⊤), φ.app ⊤ m = ψ.app ⊤ m) : φ = ψ := by
  have eq : (moduleSpecΓFunctor (R := R)).map φ = (moduleSpecΓFunctor (R := R)).map ψ :=
    ModuleCat.hom_ext (LinearMap.ext h)
  let ε := (tilde.adjunction (R := R)).counit
  apply (cancel_epi M.fromTildeΓ).mp
  change ε.app M ≫ φ = ε.app M ≫ ψ
  exact (ε.naturality φ).symm.trans
    ((congrArg (fun k => (tilde.functor R).map k ≫ ε.app N) eq).trans (ε.naturality ψ))

theorem isIso_fromTildeGamma_of_isLocalization_basicOpen
    {R : CommRingCat.{u}} (M : (Spec (.of R)).Modules)
    (hloc : ∀ g : Γ(Spec (.of R), ⊤),
      (∀ x : Γ(M, (Spec (.of R)).basicOpen g), ∃ (n : ℕ) (y : Γ(M, ⊤)),
          M.presheaf.map (homOfLE ((Spec (.of R)).basicOpen_le g)).op y
            = ((Spec (.of R)).presheaf.map (homOfLE ((Spec (.of R)).basicOpen_le g)).op).hom (g ^ n)
                • x)
        ∧ (∀ y : Γ(M, ⊤), M.presheaf.map (homOfLE ((Spec (.of R)).basicOpen_le g)).op y = 0 →
            ∃ n : ℕ, (g ^ n) • y = 0)) :
    IsIso M.fromTildeΓ := by
  have : M.IsQuasicoherent := (isQuasicoherent_iff_basicOpenLocalization M).mpr hloc
  infer_instance

theorem isIso_fromTildeGamma_of_locallyTrivial
    {R : CommRingCat.{u}} (M : (Spec (.of R)).Modules)
    (htriv : ∀ x : Spec (.of R), ∃ (V : (Spec (.of R)).Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit
        V.toScheme.ringCatSheaf)) :
    IsIso M.fromTildeΓ := by
  have : M.IsQuasicoherent := M.isQuasicoherent_of_locallyTrivial htriv
  infer_instance

end AlgebraicGeometry.Scheme.Modules
