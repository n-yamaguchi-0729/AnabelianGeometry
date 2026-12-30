/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Sections.IhomSections
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.Norm.NormModule
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnSheafificationAdjunctionUnitIotaMulti
public import Nyll.SchemeTheory.Modules.Tensor.TensorFrames
public import Nyll.SchemeTheory.Modules.PresheafInternalHom

public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnUniqueIhomEvalEq

/-! # Dual frames and determinant norms

A frame identifies each internal hom section with its value on the
chosen basis. The inverse image of one is the dual frame. On a finite
chart, transporting a basis through the restricted scalar equivalence
gives the other frame needed for the determinant norm.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite

namespace AlgebraicGeometry.Scheme.Modules

namespace IsFrameOn

variable {X Y : Scheme.{u}}

section

variable {P : X.Modules} {U V : X.Opens}

theorem dual_eq_of_ihomEval_eq {p : Γ(P, U)} (hp : IsFrameOn p V) (hVU : V ≤ U)
    {q q' : Γ(tensorDual P, V)}
    (h : ihomEval P (𝟙_ X.Modules) V (P.presheaf.map (homOfLE hVU).op p) q =
      ihomEval P (𝟙_ X.Modules) V (P.presheaf.map (homOfLE hVU).op p) q') :
    q = q' :=
  ((hp.map (homOfLE hVU)).existsUnique_ihomEval_eq (Q := 𝟙_ X.Modules)
    (ihomEval P (𝟙_ X.Modules) V (P.presheaf.map (homOfLE hVU).op p) q')).unique h rfl

theorem normalizedDual {p : Γ(P, V)} (hp : IsFrameOn p V) :
    ∃ q : Γ(tensorDual P, V), IsFrameOn q V ∧ ihomEval P (𝟙_ X.Modules) V p q = unitSection V := by
  obtain ⟨q, eq, _⟩ := hp.existsUnique_ihomEval_eq (Q := 𝟙_ X.Modules) (unitSection V)
  refine ⟨q, hp.ihom_of_eval (Q := 𝟙_ X.Modules) (θ := q) ?_, eq⟩
  rw [eq]
  exact isFrameOn_unitSection V

theorem exists_isFrameOn_dual {p : Γ(P, U)} (hp : IsFrameOn p V) (hVU : V ≤ U) :
    ∃ q : Γ(tensorDual P, V), IsFrameOn q V ∧
      ihomEval P (𝟙_ X.Modules) V (P.presheaf.map (homOfLE hVU).op p) q = unitSection V :=
  (hp.map (homOfLE hVU)).normalizedDual

end

variable (π : X ⟶ Y) {L : X.Modules} {V : Y.Opens} {d : ℕ}
  (e : Fin d → Γ((pushforward π).obj (𝟙_ X.Modules), V))
  (he : ∀ (W : Y.Opens) (hW : W ≤ V),
    ∃ b : Module.Basis (Fin d) Γ(Y, W) Γ((pushforward π).obj (𝟙_ X.Modules), W),
      ∀ i, b i = ((pushforward π).obj (𝟙_ X.Modules)).presheaf.map (homOfLE hW).op (e i))
  {s : Γ(L, π ⁻¹ᵁ V)} (hs : IsFrameOn s (π ⁻¹ᵁ V))

include he hs in
theorem exists_basis_smul_pushforward :
    ∀ (W : Y.Opens) (hW : W ≤ V),
      ∃ b : Module.Basis (Fin d) Γ(Y, W) Γ((pushforward π).obj L, W),
        ∀ i, b i = ((pushforward π).obj L).presheaf.map (homOfLE hW).op
          (show Γ((pushforward π).obj L, V) from (show Γ(X, π ⁻¹ᵁ V) from e i) • s) := by
  intro W hW
  obtain ⟨b, hb⟩ := he W hW
  let k := π.preimage_mono hW
  let T : Γ((pushforward π).obj (𝟙_ X.Modules), W) ≃ₗ[Γ(Y, W)] Γ((pushforward π).obj L, W) :=
    ((ModuleCat.restrictScalars (π.app W).hom).mapIso
      (hs.parametrization k k).toModuleIso).toLinearEquiv
  refine ⟨b.map T, fun i => ?_⟩
  rw [Module.Basis.map_apply, hb]
  exact (L.map_smul (homOfLE k) (show Γ(X, π ⁻¹ᵁ V) from e i) s).symm

end IsFrameOn

/-- The determinant section attached to a tuple of local sections. -/
def localWedge {Y : Scheme.{u}} {M : Y.Modules} {V : Y.Opens} {d : ℕ}
    (e : Fin d → Γ(M, V)) : Γ(det d M, V) :=
  exteriorToSections d M V (_root_.exteriorPower.ιMulti Γ(Y, V) d e)

theorem IsFrameOn.exists_isFrameOn_normModule {X Y : Scheme.{u}} (π : X ⟶ Y) (d : ℕ)
    {L : X.Modules} {V : Y.Opens}
    (e : Fin d → Γ((pushforward π).obj (𝟙_ X.Modules), V))
    (he : ∀ (W : Y.Opens) (hW : W ≤ V),
      ∃ b : Module.Basis (Fin d) Γ(Y, W) Γ((pushforward π).obj (𝟙_ X.Modules), W),
        ∀ i, b i = ((pushforward π).obj (𝟙_ X.Modules)).presheaf.map (homOfLE hW).op (e i))
    {s : Γ(L, π ⁻¹ᵁ V)} (hs : IsFrameOn s (π ⁻¹ᵁ V)) :
    ∃ q : Γ(tensorDual (det d ((pushforward π).obj (𝟙_ X.Modules))), V),
      IsFrameOn q V ∧
      ihomEval (det d ((pushforward π).obj (𝟙_ X.Modules))) (𝟙_ Y.Modules) V
        (localWedge (M := (pushforward π).obj (𝟙_ X.Modules)) (V := V) e) q = unitSection V ∧
      IsFrameOn (M := normModule π d L) (Scheme.Modules.tensorSections
        (localWedge (M := (pushforward π).obj L) (V := V)
          (fun i : Fin d => (show Γ((pushforward π).obj L, V) from
            (show Γ(X, π ⁻¹ᵁ V) from e i) • s))) q) V := by
  have basis : IsFrameOn (localWedge (M := (pushforward π).obj (𝟙_ X.Modules)) (V := V) e) V :=
    isFrameOn_sheafificationAdjunction_unit_iotaMulti
      (M := (pushforward π).obj (𝟙_ X.Modules)) e he
  obtain ⟨q, frame, pairing⟩ := basis.normalizedDual
  let t : Fin d → Γ((pushforward π).obj L, V) :=
    fun i => (show Γ((pushforward π).obj L, V) from (show Γ(X, π ⁻¹ᵁ V) from e i) • s)
  have transported : IsFrameOn (localWedge (M := (pushforward π).obj L) (V := V) t) V :=
    isFrameOn_sheafificationAdjunction_unit_iotaMulti (M := (pushforward π).obj L) t
      (IsFrameOn.exists_basis_smul_pushforward π e he hs)
  exact ⟨q, frame, pairing, transported.tensorSections frame⟩

end AlgebraicGeometry.Scheme.Modules
