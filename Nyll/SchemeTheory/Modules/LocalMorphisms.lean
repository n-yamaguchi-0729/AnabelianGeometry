/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.TermCongr
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.Tactic.Choose
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.Topology.Sets.OpenCover
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective
import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic
import StacksFrontier.AlgebraicGeometry.Chow.DenominatorIdeal.PullbackSections
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Restrict

/-!
# Epimorphisms and locally surjective module maps

A morphism of module sheaves is an epimorphism precisely when sections locally lift
through its components.
-/

@[expose] public section

section Hom_epi_iff_locallySurjective

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_epi_iff_locallySurjective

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
open _root_.AlgebraicGeometry.Scheme.Modules
open _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry

variable {X : Scheme.{u}}

theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.epi_iff_locallySurjective {M N : X.Modules} (φ :
  M ⟶ N) :
    Epi φ ↔ ∀ (U : X.Opens) (s : Γ(N, U)), ∀ x ∈ U, ∃ (V : X.Opens) (i : V ≤ U),
      x ∈ V ∧ N.presheaf.map (homOfLE i).op s ∈ Set.range (φ.app V) := by
  change @Epi (SheafOfModules.{u} X.ringCatSheaf) _ M N φ ↔ _
  rw [Stacks.SheafOfModules.EpiMono.epi_iff_isLocallySurjective
    (R := X.ringCatSheaf) (M := M) (N := N) φ]
  change Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) φ.mapPresheaf ↔ _
  constructor
  · intro h U s x hx
    have hs := Presheaf.imageSieve_mem (Opens.grothendieckTopology X) φ.mapPresheaf (U := op U) s
    obtain ⟨V, i, hlift, hxV⟩ := hs x hx
    exact ⟨V, i.le, hxV, hlift⟩
  · intro h
    constructor
    intro U s x hx
    obtain ⟨V, hVU, hxV, hlift⟩ := h U s x hx
    exact ⟨V, homOfLE hVU, hlift, hxV⟩


end AlgebraicGeometry.Scheme.Modules
end AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_epi_iff_locallySurjective
end ProofImplementation

end Hom_epi_iff_locallySurjective

section Hom_mono_iff_injective

/-!
# Monomorphisms of module sheaves

Characterizes monomorphisms of scheme modules by injectivity on sections.
-/

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_mono_iff_injective

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.mono_iff_injective
    {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) :
    Mono φ ↔ ∀ U : X.Opens, Function.Injective (φ.app U) := by
  change @Mono (SheafOfModules.{u} X.ringCatSheaf) _ M N φ ↔ _
  rw [SheafOfModules.mono_iff_forall_app_injective
    (R := X.ringCatSheaf) (M := M) (N := N) φ]
  exact ⟨fun h U => h (op U), fun h U => h U.unop⟩
end AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_mono_iff_injective
end ProofImplementation

end Hom_mono_iff_injective

section Hom_isIso_of_isIso_app_of_iSup_eq_top

/-!
# Detecting module isomorphisms on an open cover

A morphism is an isomorphism if its components are isomorphisms on opens contained
in the members of a cover.
-/

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_Hom_isIso_of_isIso_app_of_iSup_eq_top

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top {X :
  Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) {ι : Type v}
    (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (h : ∀ (i : ι) (V : X.Opens), V ≤ U i → IsIso (φ.app V)) : IsIso φ := by
  refine Stacks.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_restrict
    φ U (TopologicalSpace.IsOpenCover.mk hU) fun i => ?_
  exact Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun V => h i ((U i).ι ''ᵁ V) ((U i).ι_image_le V)
end AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_Hom_isIso_of_isIso_app_of_iSup_eq_top
end ProofImplementation

end Hom_isIso_of_isIso_app_of_iSup_eq_top

section isZero_of_forall_exists_isZero_pullback_obj

/-!
# Vanishing of modules detected by pullback

Detects a zero module from vanishing pullbacks on a family covering all points.
-/

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_isZero_of_forall_exists_isZero_pullback_obj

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
open _root_.AlgebraicGeometry.Scheme.Modules
open _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry

variable {X : Scheme.{u}}

lemma sections_eq_zero_of_isZero_pullback_ι {M : X.Modules} (U : X.Opens)
    (hU : IsZero ((Scheme.Modules.pullback U.ι).obj M)) (W : X.Opens) (hWU : W ≤ U)
    (s : Γ(M, W)) : s = 0 := by
  have hrestrict : IsZero ((restrictFunctor U.ι).obj M) :=
    hU.of_iso ((restrictFunctorIsoPullback U.ι).app M)
  let F := SheafOfModules.evaluation.{u} (U : Scheme.{u}).ringCatSheaf (op (U.ι ⁻¹ᵁ W))
  have : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have hsections : Subsingleton Γ(M, U.ι ''ᵁ (U.ι ⁻¹ᵁ W)) :=
    by
      have h := ModuleCat.isZero_iff_subsingleton.1 (F.map_isZero hrestrict)
      exact h
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.2 hWU] at hsections
  exact @Subsingleton.elim _ hsections s 0

theorem _root_.AlgebraicGeometry.Scheme.Modules.isZero_of_forall_exists_isZero_pullback_obj (M :
  X.Modules)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsZero ((Scheme.Modules.pullback U.ι).obj M)) :
    IsZero M := by
  choose U hxU hU using h
  have hcover : IsOpenCover U :=
    IsOpenCover.mk (top_le_iff.mp fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩)
  have : IsIso (0 : M ⟶ M) := by
    refine Stacks.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_restrict 0 U hcover fun x => ?_
    have hz := (hU x).of_iso ((restrictFunctorIsoPullback (U x).ι).app M)
    rw [hz.eq_of_src ((restrictFunctor (U x).ι).map (0 : M ⟶ M)) (𝟙 _)]
    infer_instance
  rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : M ⟶ M), zero_comp]

end AlgebraicGeometry.Scheme.Modules
end Scheme_Modules_isZero_of_forall_exists_isZero_pullback_obj
end AlgebraicCurves.Geometry.Sheaves.Proofs
end ProofImplementation

end isZero_of_forall_exists_isZero_pullback_obj

section Hom_isIso_of_forall_exists_isIso_pullback_map

/-!
# Detecting isomorphisms by local pullback

A module morphism is an isomorphism when its pullback is an isomorphism
on an open neighborhood of each point.
-/

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_Hom_isIso_of_forall_exists_isIso_pullback_map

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
open _root_.AlgebraicGeometry.Scheme.Modules
open _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry

variable {X : Scheme.{u}}

lemma restrictFunctor_map_app' {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens)
    (W : (U : Scheme.{u}).Opens) :
    ((restrictFunctor U.ι).map φ).app W = φ.app (U.ι ''ᵁ W) :=
  (Stacks.AlgebraicGeometry.ModuleHomGlue.appImage_eq_app U.ι
    ((restrictFunctor U.ι).map φ) W).symm.trans
    (Stacks.AlgebraicGeometry.ModuleHomGlue.appImage_restrictFunctor_map U.ι φ W)

lemma isIso_app_of_isIso_pullback_ι_map {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens)
    (hU : IsIso ((Scheme.Modules.pullback U.ι).map φ)) (W : X.Opens) (hWU : W ≤ U) :
    IsIso (φ.app W) := by
  let F := Scheme.Modules.toPresheaf (U : Scheme.{u}) ⋙
    (CategoryTheory.evaluation _ Ab.{u}).obj (op (U.ι ⁻¹ᵁ W))
  have : IsIso ((restrictFunctor U.ι).map φ) :=
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback U.ι) φ).2 hU
  have hsections := F.map_isIso ((restrictFunctor U.ι).map φ)
  change IsIso (((restrictFunctor U.ι).map φ).app (U.ι ⁻¹ᵁ W)) at hsections
  have hW : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W :=
    Stacks.AlgebraicGeometry.ModuleHomGlue.image_preimage_eq_self U.ι
      (by simpa only [U.ι_image_top] using hWU)
  rw [restrictFunctor_map_app'] at hsections
  exact (congrArg (fun Z : X.Opens => IsIso (φ.app Z)) hW).mp hsections

theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.isIso_of_forall_exists_isIso_pullback_map {M N :
  X.Modules} (φ : M ⟶ N)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsIso ((Scheme.Modules.pullback U.ι).map φ)) :
    IsIso φ := by
  choose U hxU hU using h
  have hcover : IsOpenCover U :=
    IsOpenCover.mk (top_le_iff.mp fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩)
  exact Stacks.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_restrict φ U hcover fun x =>
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback (U x).ι) φ).2 (hU x)

end AlgebraicGeometry.Scheme.Modules
end Scheme_Modules_Hom_isIso_of_forall_exists_isIso_pullback_map
end AlgebraicCurves.Geometry.Sheaves.Proofs
end ProofImplementation

end Hom_isIso_of_forall_exists_isIso_pullback_map
