/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Functoriality.PullbackSections
public import Nyll.SchemeTheory.Modules.Functoriality.SpecPullbackSections
public import Nyll.SchemeTheory.Modules.Quasicoherent.QuasicoherentPullback
public import Nyll.SchemeTheory.Modules.Sections.AffinePullbackUnit
public import Nyll.SchemeTheory.Modules.Sections.InverseLimit
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import StacksFrontier.AlgebraicGeometry.PullbackSections.Affine

/-!
# Actual pullback sections for arbitrary affine opens

For a quasicoherent module, the original scalar-extension section map
is invertible whenever the two chosen opens are affine and the source
open is contained in the inverse image of the target open.

The Stacks comparison agrees with this scalar-adjoint map on `1 ⊗ x`.
Both maps evaluate the original pullback unit and then restrict to the
chosen affine open.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite
open scoped ChangeOfRings TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
  (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)

include hU hV

/-- The original scalar-extension map on affine sections of a
quasicoherent module is an isomorphism. -/
theorem isIso_pullbackSectionsMap (M : Y.Modules) [M.IsQuasicoherent] :
    IsIso (pullbackSectionsMap f U V hVU M) := by
  let e := AlgebraicGeometry.affinePullbackSectionsBaseChangeIso f M hU hV hVU
  have sameMap : pullbackSectionsMap f U V hVU M = e.hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    have h := AlgebraicGeometry.affinePullbackSectionsBaseChangeIso_one_tmul f M hU hV hVU x
    have a := pullbackSectionsMap_one_tmul f U V hVU M x
    refine a.trans ?_
    refine Eq.trans (b := Scheme.Modules.pullbackSection f M U V hVU x) ?_ ?_
    · rfl
    refine h.symm.trans ?_
    apply congrArg e.hom
    rfl
  rw [sameMap]
  exact e.isIso_hom

/-- Original sections of the actual affine pullback are the scalar
extension of the original sections along the actual section ring map. -/
def affinePullbackSectionsEquiv (M : Y.Modules) [M.IsQuasicoherent] :
    (ModuleCat.extendScalars (f.appLE U V hVU).hom).obj ((moduleSectionsFunctor U).obj M)
      ≃ₗ[Γ(X, V)]
      Γ((pullback f).obj M, V) := by
  let α := pullbackSectionsMap f U V hVU M
  have hα : IsIso α := isIso_pullbackSectionsMap f U V hU hV hVU M
  exact (asIso α).toLinearEquiv

/-- The affine pullback equivalence retains the original scalar times
the original unit section restricted to the chosen affine open. -/
theorem affinePullbackSectionsEquiv_tmul (M : Y.Modules) [M.IsQuasicoherent]
    (s : Γ(X, V)) (x : Γ(M, U)) :
    affinePullbackSectionsEquiv f U V hU hV hVU M
        (s ⊗ₜ[Γ(Y, U),(f.appLE U V hVU).hom] x) =
      s • ((pullback f).obj M).presheaf.map (homOfLE hVU).op (pullbackLocalSection f x) :=
  pullbackSectionsMap_tmul f U V hVU M s x

end AlgebraicGeometry.Scheme.Modules
