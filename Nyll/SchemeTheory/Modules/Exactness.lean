/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.TermCongr
public import Nyll.SchemeTheory.Modules.LocalMorphisms
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Sites.LocallyBijective
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExactOfLocallyExactSections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseShortExact

import Nyll.SchemeTheory.Modules.Sections.KernelSections

/-! # Local criteria for exactness and lifts of kernel sections -/

@[expose] public section

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory Limits

universe u

/-- The kernel inclusion factors through the first differential. Apply
this factorization to the section of the kernel determined by m. -/
theorem exists_app_eq_of_exact_of_app_eq_zero {X : Scheme.{u}}
    (S : ShortComplex X.Modules) (hS : S.Exact) [Mono S.f]
    (U : X.Opens) (m : Γ(S.X₂, U)) (hm : S.g.app U m = 0) :
    ∃ e : Γ(S.X₁, U), S.f.app U e = m := by
  let y : ↥(((moduleSectionsFunctor U).map S.g).hom.ker) := ⟨m, hm⟩
  let z : Γ(kernel S.g, U) := (kernelSectionsEquiv S.g U).symm y
  obtain ⟨k, hk⟩ := hS.lift' (kernel.ι S.g) (kernel.condition S.g)
  refine ⟨k.app U z, ?_⟩
  have eq := congrArg (fun a : kernel S.g ⟶ S.X₂ => a.app U z) hk
  exact eq.trans (kernelSectionsEquiv_symm_apply S.g U y)

end AlgebraicGeometry.Scheme.Modules

section shortExact_of_app_injective_of_locallySurjective_of_locallyExact

/-!
# Short exactness from sectionwise and local conditions

Sectionwise injectivity, local surjectivity, and local lifting of kernel sections
establish short exactness of a complex of module sheaves.
-/

section ProofImplementation

namespace AlgebraicGeometry.Scheme.Modules

universe u

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
  _root_.Opposite _root_.TopologicalSpace

theorem shortExact_of_app_injective_of_locallySurjective_of_locallyExact
    {X : Scheme.{u}} (S : ShortComplex X.Modules)
    (hf : ∀ U : X.Opens, Function.Injective (S.f.app U))
    (hg : ∀ (U : X.Opens) (s : Γ(S.X₃, U)), ∀ x ∈ U, ∃ (V : X.Opens) (i : V ≤ U),
      x ∈ V ∧ S.X₃.presheaf.map (homOfLE i).op s ∈ Set.range (S.g.app V))
    (hfg : ∀ (U : X.Opens) (m : Γ(S.X₂, U)), S.g.app U m = 0 → ∀ x ∈ U, ∃ (V : X.Opens) (i : V ≤ U),
      x ∈ V ∧ S.X₂.presheaf.map (homOfLE i).op m ∈ Set.range (S.f.app V)) :
    S.ShortExact where
  mono_f := by
    change @Mono (SheafOfModules.{u} X.ringCatSheaf) _ S.X₁ S.X₂ S.f
    exact SheafOfModules.mono_of_sectionwise_injective
      (R := X.ringCatSheaf) (M := S.X₁) (N := S.X₂) S.f (fun U => hf U.unop)
  epi_g := (Scheme.Modules.Hom.epi_iff_locallySurjective S.g).2 hg
  exact := by
    let T : ShortComplex (SheafOfModules.{u} X.ringCatSheaf) := S
    change T.Exact
    apply SheafOfModules.exact_of_locally_exists_preimage T
    intro U m hm
    refine ⟨Presheaf.imageSieve S.f.mapPresheaf m, ?_, ?_⟩
    · intro x hx
      obtain ⟨V, hVU, hxV, hlift⟩ := hfg U m hm x hx
      exact ⟨V, homOfLE hVU, hlift, hxV⟩
    · intro V i hi
      exact hi

end AlgebraicGeometry.Scheme.Modules
end ProofImplementation

end shortExact_of_app_injective_of_locallySurjective_of_locallyExact

section epi_sheafification_map_of_locallySurjective

/-!
# Epimorphisms induced by locally surjective presheaf maps

Sheafification turns a locally surjective morphism of module presheaves into an epimorphism.
-/

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_epi_sheafification_map_of_locallySurjective

universe u

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry
open _root_.Opposite
open _root_.TopologicalSpace

universe v v' u'

namespace PresheafOfModules
open _root_.PresheafOfModules
open _root_.PresheafOfModules

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{u}} {R : Sheaf J RingCat.{u}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

theorem epi_sheafification_map_of_isLocallySurjective {P Q : PresheafOfModules.{v} R₀}
    (ψ : P ⟶ Q) [Presheaf.IsLocallySurjective J ((toPresheaf R₀).map ψ)] :
    Epi ((sheafification.{v} α).map ψ) := by
  refine Stacks.SheafOfModules.EpiMono.epi_of_isLocallySurjective
    (R := R) ((sheafification.{v} α).map ψ) ?_
  change Sheaf.IsLocallySurjective
    ((presheafToSheaf J AddCommGrpCat.{v}).map ((toPresheaf R₀).map ψ))
  exact (Presheaf.isLocallySurjective_presheafToSheaf_map_iff J _).2 inferInstance

end PresheafOfModules

namespace AlgebraicGeometry
open _root_.AlgebraicGeometry
namespace Scheme
open _root_.AlgebraicGeometry.Scheme
namespace Modules
open _root_.AlgebraicGeometry.Scheme.Modules
open _root_.AlgebraicGeometry.Scheme.Modules
open _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry

variable {X : Scheme.{u}}

theorem _root_.AlgebraicGeometry.Scheme.Modules.epi_sheafification_map_of_locallySurjective {P Q :
  X.PresheafOfModules} (ψ : P ⟶ Q)
    (h : ∀ (U : X.Opens) (s : Q.obj (op U)), ∀ x ∈ U, ∃ (V : X.Opens) (i : V ≤ U),
      x ∈ V ∧ Q.map (homOfLE i).op s ∈ Set.range (ψ.app (op V))) :
    Epi ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map ψ) := by
  have hψ : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map ψ) := by
    constructor
    intro U s x hx
    obtain ⟨V, hVU, hxV, hlift⟩ := h U s x hx
    exact ⟨V, homOfLE hVU, hlift, hxV⟩
  exact PresheafOfModules.epi_sheafification_map_of_isLocallySurjective (𝟙 X.ringCatSheaf.obj) ψ


end AlgebraicGeometry.Scheme.Modules
end Scheme_Modules_epi_sheafification_map_of_locallySurjective
end AlgebraicCurves.Geometry.Sheaves.Proofs
end ProofImplementation

end epi_sheafification_map_of_locallySurjective

section shortExact_map_pushforward_of_forall_exists_surjective_app

/-!
# Short exactness after pushforward

Local surjectivity of the second map on inverse images of opens ensures that pushforward
preserves the short exact complex.
-/

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_shortExact_map_pushforward_of_forall_exists_surjective_app

universe u

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry
open _root_.Opposite
open _root_.TopologicalSpace

namespace AlgebraicGeometry
open _root_.AlgebraicGeometry
namespace Scheme
open _root_.AlgebraicGeometry.Scheme
namespace Modules
open _root_.AlgebraicGeometry.Scheme.Modules
namespace PushSES
open _root_.AlgebraicGeometry.Scheme.Modules
open _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry

variable {X T : Scheme.{u}} (π : X ⟶ T) (S : ShortComplex X.Modules)

theorem g_app_eq (U : T.Opens) (m : Γ(S.X₂, π ⁻¹ᵁ U)) :
    (S.map (Scheme.Modules.pushforward π)).g.app U m = S.g.app (π ⁻¹ᵁ U) m :=
  ConcreteCategory.congr_hom (Scheme.Modules.pushforward_map_app π S.g U) m

theorem f_app_eq (U : T.Opens) (m : Γ(S.X₁, π ⁻¹ᵁ U)) :
    (S.map (Scheme.Modules.pushforward π)).f.app U m = S.f.app (π ⁻¹ᵁ U) m :=
  ConcreteCategory.congr_hom (Scheme.Modules.pushforward_map_app π S.f U) m

theorem shortExact (hS : S.ShortExact)
    (hsurj : ∀ (U : T.Opens), ∀ y ∈ U, ∃ V : T.Opens, y ∈ V ∧ V ≤ U ∧
      Function.Surjective (S.g.app (π ⁻¹ᵁ V))) :
    (S.map (Scheme.Modules.pushforward π)).ShortExact := by
  let F := Scheme.Modules.pushforward π
  have := hS.mono_f
  refine { exact := hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance
           mono_f := F.map_mono S.f
           epi_g := ?_ }
  refine (Scheme.Modules.Hom.epi_iff_locallySurjective (F.map S.g)).2 ?_
  intro U s y hy
  obtain ⟨V, hyV, hVU, hV⟩ := hsurj U y hy
  refine ⟨V, hVU, hyV, ?_⟩
  change (F.obj S.X₃).presheaf.map (homOfLE hVU).op s ∈ Set.range (S.g.app (π ⁻¹ᵁ V))
  exact hV _

end AlgebraicGeometry.Scheme.Modules.PushSES

theorem
  _root_.AlgebraicGeometry.Scheme.Modules.shortExact_map_pushforward_of_forall_exists_surjective_app
    {X T : Scheme.{u}} (π : X ⟶ T) (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (hsurj : ∀ (U : T.Opens), ∀ y ∈ U, ∃ V : T.Opens, y ∈ V ∧ V ≤ U ∧
      Function.Surjective (S.g.app (π ⁻¹ᵁ V))) :
    (S.map (Scheme.Modules.pushforward π)).ShortExact :=
  AlgebraicGeometry.Scheme.Modules.PushSES.shortExact π S hS hsurj
end Scheme_Modules_shortExact_map_pushforward_of_forall_exists_surjective_app
end AlgebraicCurves.Geometry.Sheaves.Proofs
end ProofImplementation

end shortExact_map_pushforward_of_forall_exists_surjective_app
