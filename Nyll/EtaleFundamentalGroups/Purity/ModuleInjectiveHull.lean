/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Purity.EssentialModuleExtension
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import StacksFrontier.Algebra.Module.InjectiveHull.Basic.Existence
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Existence of injective hulls for modules

Use the Stacks hull in the module category. Essentiality of its range
gives a nonzero scalar multiple in every nonzero cyclic submodule,
which yields the disjointness criterion used for torsion modules.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace EtaleFundamentalGroups.Purity

universe u

variable {R : Type u} [Ring R]

/-- Translate essentiality of a categorical hull into the intersection
condition for the range of the corresponding linear map. -/
theorem essential_range_of_hull {M E : ModuleCat.{u} R} (i : M ⟶ E)
    [Mono i] (hull : Module.IsInjectiveHull i) :
    IsEssentialSubmodule (LinearMap.range i.hom) := by
  have ess := (Module.isEssentialMono_subtype_iff (N := E) (LinearMap.range i.hom)).mp
    ((Module.isEssentialMono_iff_range i).mp hull.2)
  intro L disjoint
  apply bot_unique
  intro x hx
  change x = 0
  by_contra nonzero
  obtain ⟨r, hr, hne⟩ := ess x nonzero
  exact hne (Submodule.disjoint_def.mp disjoint (r • x) hr (L.smul_mem r hx))

/-- A linear embedding into an injective module with essential range
presents a hull in the sense of Stacks. -/
theorem hull_of_essential_range {M E : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] [Module.Injective R E] (i : M →ₗ[R] E)
    [Mono (ModuleCat.ofHom i)] (h : IsEssentialSubmodule (LinearMap.range i)) :
    Module.IsInjectiveHull (ModuleCat.ofHom i) := by
  refine ⟨(Module.injective_iff_injective_object R E).mp inferInstance, ?_⟩
  apply (Module.isEssentialMono_iff_range (ModuleCat.ofHom i)).mpr
  apply (Module.isEssentialMono_subtype_iff (N := ModuleCat.of R E) (LinearMap.range i)).mpr
  intro x hx
  by_contra missing
  have zero : Submodule.span R {x} = ⊥ := by
    apply h
    refine Submodule.disjoint_def.mpr fun y hy mem => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp mem
    by_contra ne
    exact missing ⟨a, hy, ne⟩
  exact hx (show x ∈ (⊥ : Submodule R E) from zero ▸ Submodule.mem_span_singleton_self x)

/-- Every module admits an embedding with essential image into an
injective module in the same universe. -/
theorem exists_module_injective_hull (M : ModuleCat.{u} R) :
    ∃ (E : ModuleCat.{u} R) (i : M →ₗ[R] E),
      Function.Injective i ∧ IsEssentialSubmodule (LinearMap.range i) ∧
        Module.Injective R E := by
  obtain ⟨E, i, mono, hull⟩ := Module.exists_isInjectiveHull.{u, u} R M
  have : Mono i := mono
  exact ⟨E, i.hom, (ModuleCat.mono_iff_injective i).mp mono,
    essential_range_of_hull i hull, (Module.injective_iff_injective_object R E).mpr hull.1⟩

end EtaleFundamentalGroups.Purity

end
