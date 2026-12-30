/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Sites.ConstantPullback
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Continuous
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.RestrictionSectionsCorepresentation

/-!
# Coherence of constant sheaves under a site isomorphism

If a site endofunctor is naturally isomorphic to the identity, the induced
identity comparison on inverse image agrees on constant sheaves with the
comparison from the constant-sheaf adjunction.
-/

@[expose] public section

noncomputable section

universe uC vC uA vA

open CategoryTheory Limits Opposite

namespace EtaleCohomology.Sites

variable {C : Type uC} [Category.{vC} C] (J : GrothendieckTopology C)
  (A : Type uA) [Category.{vA} A] [HasWeakSheafify J A]

/-- The inverse-image identity comparison attached to an actual site
isomorphism agrees with the canonical comparison on constant sheaves. -/
theorem constantSheafCompLeftAdjointIso_hom_of_siteIso
    (F : C ⥤ C) [F.IsContinuous J J] (e : F ≅ 𝟭 C)
    {T : C} (hT : IsTerminal T) (hFT : IsTerminal (F.obj T))
    (L : Sheaf J A ⥤ Sheaf J A) (adj : L ⊣ F.sheafPushforwardContinuous A J J)
    (M : A) :
    (constantSheafCompLeftAdjointIso F A hT hFT L adj).hom.app M =
      (adj.leftAdjointUniq (Adjunction.id.ofNatIsoRight
        (Functor.sheafPushforwardContinuousId' e A J).symm)).hom.app
          ((constantSheaf J A).obj M) := by
  let C₀ : A ⥤ Sheaf J A := constantSheaf J A
  let G : Sheaf J A ⥤ Sheaf J A := F.sheafPushforwardContinuous A J J
  let Γ : Sheaf J A ⥤ A := (sheafSections J A).obj (op T)
  let a : C₀ ⊣ Γ := constantSheafAdj J A hT
  let b : C₀ ⊣ G ⋙ Γ := constantSheafAdj J A hFT
  let β : G ≅ 𝟭 (Sheaf J A) := Functor.sheafPushforwardContinuousId' e A J
  let d : 𝟭 (Sheaf J A) ⊣ G := Adjunction.id.ofNatIsoRight β.symm
  let τ : L ≅ 𝟭 (Sheaf J A) := adj.leftAdjointUniq d
  have hτ : adj.homEquiv (C₀.obj M) (C₀.obj M) (τ.hom.app (C₀.obj M)) =
      β.inv.app (C₀.obj M) := by
    have h := Adjunction.homEquiv_leftAdjointUniq_hom_app adj d (C₀.obj M)
    change adj.homEquiv (C₀.obj M) (C₀.obj M) (τ.hom.app (C₀.obj M)) =
      𝟙 _ ≫ β.inv.app (C₀.obj M) at h
    simpa only [Category.id_comp] using h
  have hβ : (β.inv.app (C₀.obj M)).hom.app (op T) =
      ((constantSheaf J A).obj M).obj.map (e.hom.app T).op := by
    change 𝟙 _ ≫ ((constantSheaf J A).obj M).obj.map (e.hom.app T).op = _
    exact Category.id_comp _
  have hright : ((a.comp adj).homEquiv M (C₀.obj M))
      (τ.hom.app (C₀.obj M)) = b.unit.app M := by
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply, hτ, Adjunction.homEquiv_unit]
    change (constantSheafAdj J A hT).unit.app M ≫
      (β.inv.app (C₀.obj M)).hom.app (op T) = (constantSheafAdj J A hFT).unit.app M
    rw [hβ]
    exact Stacks.EtaleCohomology.constantSheafAdj_unit_app_comp_map J A hT hFT (e.hom.app T) M
  apply ((a.comp adj).homEquiv M (C₀.obj M)).injective
  change ((a.comp adj).homEquiv M (C₀.obj M))
      (((a.comp adj).leftAdjointUniq b).hom.app M) =
    ((a.comp adj).homEquiv M (C₀.obj M)) (τ.hom.app (C₀.obj M))
  exact (Adjunction.homEquiv_leftAdjointUniq_hom_app (a.comp adj) b M).trans hright.symm

end EtaleCohomology.Sites
