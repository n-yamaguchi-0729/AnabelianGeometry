/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Gluing a section in the local image of an injective sheaf morphism

Only the image sieve of the specified section needs to cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

namespace EtaleCohomology.Sites

universe u v w

/-- A section locally in the image of an objectwise injective sheaf morphism
has a global preimage. -/
theorem exists_section_lift_of_imageSieve_mem
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {F G : Sheaf J (Type w)} (η : F ⟶ G)
    (hη : ∀ U : Cᵒᵖ, Function.Injective (η.hom.app U))
    {U : C} (s : G.obj.obj (op U))
    (hs : Presheaf.imageSieve η.hom s ∈ J U) :
    ∃ a : F.obj.obj (op U), η.hom.app (op U) a = s := by
  have : ∀ V, Mono (η.hom.app V) := fun V => (mono_iff_injective _).mpr (hη V)
  have : Mono η.hom := NatTrans.mono_of_mono_app _
  let a := Presieve.FamilyOfElements.localPreimage η.hom s
  have image : (a.map η.hom).IsAmalgamation s :=
    Presieve.FamilyOfElements.isAmalgamation_map_localPreimage η.hom s
  have compatible := Presieve.is_compatible_of_exists_amalgamation _ ⟨s, image⟩
  have src := (isSheaf_iff_isSheaf_of_type J F.obj).mp F.property _ hs
  have tgt := (isSheaf_iff_isSheaf_of_type J G.obj).mp G.property _ hs
  obtain ⟨x, hx⟩ := (src a (Presieve.FamilyOfElements.Compatible.of_mono η.hom compatible)).exists
  exact ⟨x, (tgt _ compatible).unique (hx.map η.hom) image⟩

end EtaleCohomology.Sites
