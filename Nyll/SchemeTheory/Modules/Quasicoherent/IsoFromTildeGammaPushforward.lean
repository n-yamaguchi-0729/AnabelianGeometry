/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import StacksFrontier.AlgebraicGeometry.Scheme.FunctorialityQuasiCoherent.Basic.Pushforward
/-!
# Global sections and pushforward of locally trivial modules

For a scheme with a two-affine-open cover, the pushforward of a locally trivial
module is the sheaf associated to its module of global sections on the affine base.

Quasi-coherence of the pushforward along a qcqs morphism gives the result (Stacks, Tag 01LC).
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

theorem quasiSeparatedSpace_of_two_affine_opens {X : Scheme.{u}}
    {U0 U1 : X.Opens}
    (hU0 : IsAffineOpen U0) (hU1 : IsAffineOpen U1) (hsup : U0 ⊔ U1 = ⊤)
    (hinf : IsAffineOpen (U0 ⊓ U1)) : QuasiSeparatedSpace X := by
  let U : Bool → X.Opens := fun b => if b then U0 else U1
  have hcover : IsOpenCover U := IsOpenCover.mk ((iSup_bool_eq (f := U)).trans hsup)
  refine _root_.AlgebraicGeometry.Scheme.quasiSeparatedSpace_of_isOpenCover U hcover ?_ ?_
  · intro b
    cases b
    · exact hU1
    · exact hU0
  · intro i j
    cases i <;> cases j
    · change IsCompact ((U1 : Set X) ∩ (U1 : Set X))
      rw [Set.inter_self]
      exact hU1.isCompact
    · change IsCompact ((U1 : Set X) ∩ (U0 : Set X))
      rw [Set.inter_comm]
      exact hinf.isCompact
    · exact hinf.isCompact
    · change IsCompact ((U0 : Set X) ∩ (U0 : Set X))
      rw [Set.inter_self]
      exact hU0.isCompact

/-- The pushforward of a locally trivial module along a scheme with a two-affine-open
cover is the associated module sheaf of its global sections over the affine base. -/
theorem isIso_fromTildeGamma_pushforward_of_locallyTrivial
    {A : Type u} [CommRing A] {X : Scheme.{u}} (π : X ⟶ Spec (.of A)) (𝒱 : X.TwoAffineOpenCover)
    (M : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
          :
    IsIso (Scheme.Modules.fromTildeΓ (R := .of A) ((Scheme.Modules.pushforward π).obj M)) := by
  let : CompactSpace X := isCompact_univ_iff.mp (by
    change IsCompact ((⊤ : X.Opens) : Set X)
    rw [← 𝒱.sup_eq_top, Opens.coe_sup]
    exact 𝒱.isAffineOpen_U0.isCompact.union 𝒱.isAffineOpen_U1.isCompact)
  let : QuasiSeparatedSpace X := quasiSeparatedSpace_of_two_affine_opens
    𝒱.isAffineOpen_U0 𝒱.isAffineOpen_U1 𝒱.sup_eq_top 𝒱.isAffineOpen_inf
  let : M.IsQuasicoherent := M.isQuasicoherent_of_locallyTrivial htriv
  exact (AlgebraicGeometry.isQuasicoherent_iff_isIso_fromTildeΓ ((pushforward π).obj M)).mp
    (AlgebraicGeometry.pushforward_isQuasicoherent π M)

end AlgebraicGeometry.Scheme.Modules
