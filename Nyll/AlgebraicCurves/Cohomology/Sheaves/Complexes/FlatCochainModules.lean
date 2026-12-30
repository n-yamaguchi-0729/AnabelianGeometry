/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
public import StacksFrontier.AlgebraicGeometry.Flatness.PureModules.FlatLocus
public import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleFlat
import StacksFrontier.AlgebraicGeometry.Flatness.ExtendingFromOpen.OpenImmersion

/-!
# Flatness of ordered Čech cochains

A local trivialization identifies the stalk of the module with the stalk of the structure sheaf.
Stacks transfers relative flatness through this identification and to affine sections.
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.OModulePresheaf

private theorem flatOver_of_locallyTrivial {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    (M : X.Modules) (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit
        U.toScheme.ringCatSheaf)) :
    IsFlatOver f.toLRSHom.toShHom M := by
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := htriv x
  let y : U.toScheme := ⟨x, hx⟩
  let e' := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app M ≪≫ e
  exact (isFlatOverAt_restrict_iff U.ι f M y).mp
    (isFlatOverAt_of_moduleIso (U.ι ≫ f).toLRSHom.toShHom e'.symm y
      (isFlatOver_unit_of_flat (U.ι ≫ f) y))

/-- On a scheme separated and flat over an affine base, the Čech cochains of a locally trivial
module sheaf are flat over the base ring. -/
theorem flat_cochain_ofModules_of_locallyTrivial
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [Flat π] [IsSeparated π]
    (M : V.Modules)
    (htriv : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (K : V.OrderedAffineCover) (i : ℕ) :
    Module.Flat R ((toOModulePresheaf π M).cochain K i) := by
  let F := toOModulePresheaf π M
  have hFlat := flatOver_of_locallyTrivial π M htriv
  have : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_of_locallyTrivial M htriv
  have : ∀ s : K.Idx i, Module.Flat R (F.obj (K.inter s)) := fun s =>
    Stacks.Cech.sections_flat π M hFlat (K.inter s)
      (Stacks.Cech.inter_isAffineOpen π K.U K.isAffineOpen s.val)
  exact Stacks.Cech.flat_pi_of_finite (fun s : K.Idx i => F.obj (K.inter s))

end AlgebraicGeometry.OModulePresheaf
