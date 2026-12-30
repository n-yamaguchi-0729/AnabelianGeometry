/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.SchemeTheory.Modules.Frames.Frames

/-! # Changing the module of a projective presentation -/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules.ProjPresentation

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
    {M P : X.Modules} {N : ℕ}

theorem framing (d : M.ProjPresentation f N) (i : Fin (N + 1)) :
    IsFrameOn (d.σ i) (d.toProj ⁻¹ᵁ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)) :=
  fun V _ k => d.frame i V k

/-- Transport a projective presentation along a module isomorphism. -/
noncomputable def changeModule (d : M.ProjPresentation f N) (e : M ≅ P) :
    P.ProjPresentation f N where
  σ := (e.hom.app ⊤) ∘ d.σ
  toProj := d.toProj
  toProj_π := d.toProj_π
  frame i _ k := ((d.framing i).map_iso e).bijective le_top k
  app_ratio_smul i j := by
    have nat (U : X.Opens) (s : Γ(M, ⊤)) :
        e.hom.app U (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) =
          P.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (e.hom.app ⊤ s) :=
      PresheafOfModules.naturality_apply e.hom.val _ s
    simp only [Function.comp_apply, ← nat, ← Hom.app_smul, d.app_ratio_smul]

private theorem eq_of_sections_map {d d' : M.ProjPresentation f N}
    (hσ : d.σ = d'.σ) (hp : d.toProj = d'.toProj) : d = d' := by
  cases d
  cases d'
  cases hσ
  cases hp
  rfl

theorem change_back (d : M.ProjPresentation f N) (e : M ≅ P) :
    (d.changeModule e).changeModule e.symm = d := by
  refine eq_of_sections_map ?_ rfl
  funext i
  exact congr($(e.hom_inv_id).app ⊤ (d.σ i))

/-- Presentations with fixed target are invariant under isomorphism. -/
noncomputable def moduleEquiv (e : M ≅ P) : M.ProjPresentation f N ≃ P.ProjPresentation f N where
  toFun d := d.changeModule e
  invFun d := d.changeModule e.symm
  left_inv d := change_back d e
  right_inv d := change_back d e.symm

end

theorem exists_of_iso
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {M M' : X.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation f N) (e : M ≅ M') :
    ∃ 𝔓' : M'.ProjPresentation f N, 𝔓'.toProj = 𝔓.toProj ∧ ∀ i, 𝔓'.σ i = (e.hom.app ⊤) (𝔓.σ i) :=
  ⟨moduleEquiv e 𝔓, rfl, fun _ => rfl⟩

end AlgebraicGeometry.Scheme.Modules.ProjPresentation
