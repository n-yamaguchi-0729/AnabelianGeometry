/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.Transport
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankPullbackFree

/-! # Local bases of constant rank

Use restriction to transport bases through arbitrary base change. The
pullback formulation remains available to the affine and projective clients.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {n : ℕ} {M N : X.Modules}

/-- An open of the scheme equipped locally with a specified free model. -/
abbrev HasFreeModel (n : ℕ) (M : X.Modules) (U : X.Opens) : Prop :=
  Nonempty ((pullback U.ι).obj M ≅ SheafOfModules.free.{u} (ULift.{u} (Fin n)))

/-- Local freeness with a constant finite number of basis vectors. -/
structure IsLocallyFreeOfRank (n : ℕ) (M : X.Modules) : Prop where
  /-- Each point lies in an open carrying a free model. -/
  exists_trivialization : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ HasFreeModel n M U

/-- Base change of a specified free model on the full inverse image. -/
theorem HasFreeModel.pullback {Y : Scheme.{u}} (f : X ⟶ Y) {E : Y.Modules} {V : Y.Opens}
    (h : HasFreeModel n E V) : HasFreeModel n ((Modules.pullback f).obj E) (f ⁻¹ᵁ V) :=
  h.map fun e =>
    (restrictFunctorIsoPullback (f ⁻¹ᵁ V).ι).symm.app _ ≪≫
      restrictPullbackIsoFree E f V (ULift.{u} (Fin n))
        ((restrictFunctorIsoPullback V.ι).app E ≪≫ e)

namespace IsLocallyFreeOfRank

theorem of_iso (e : M ≅ N) (h : IsLocallyFreeOfRank n M) : IsLocallyFreeOfRank n N :=
  ⟨fun x => (h.exists_trivialization x).imp fun U hu =>
    ⟨hu.1, hu.2.map fun model => (Modules.pullback U.ι).mapIso e.symm ≪≫ model⟩⟩

/-- Stacks transports a free restriction to the full inverse image of its open. -/
theorem pullback {Y : Scheme.{u}} (ψ : X ⟶ Y) {n : ℕ} {E : Y.Modules}
    (hE : IsLocallyFreeOfRank n E) :
    IsLocallyFreeOfRank n ((Modules.pullback ψ).obj E) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨V, hx, model⟩ := hE.exists_trivialization (ψ x)
  exact ⟨ψ ⁻¹ᵁ V, hx, HasFreeModel.pullback ψ model⟩

/-- A free model on a subopen also works on its image in the ambient scheme. -/
private theorem imageModel {U : X.Opens} {V : U.toScheme.Opens}
    (h : HasFreeModel n ((Modules.pullback U.ι).obj M) V) :
    HasFreeModel n M (U.ι ''ᵁ V) := by
  let f := (U.ι.isoImage V).inv
  have factor : (U.ι ''ᵁ V).ι = f ≫ V.ι ≫ U.ι := (U.ι.isoImage_inv_ι V).symm
  refine h.map fun model => ?_
  let pair := (pullbackComp V.ι U.ι).symm.app M ≪≫ model
  exact (pullbackCongr factor).app M ≪≫ (pullbackComp f (V.ι ≫ U.ι)).symm.app M ≪≫
    (Modules.pullback f).mapIso pair ≪≫ pullbackFreeIso f _

theorem of_forall_exists_opens
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      IsLocallyFreeOfRank n ((Modules.pullback U.ι).obj M)) :
    IsLocallyFreeOfRank n M := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hx, ranks⟩ := h x
  obtain ⟨V, hy, model⟩ := ranks.exists_trivialization ⟨x, hx⟩
  exact ⟨U.ι ''ᵁ V, ⟨⟨x, hx⟩, hy, rfl⟩, imageModel (U := U) (V := V) model⟩

end IsLocallyFreeOfRank

end AlgebraicGeometry.Scheme.Modules
