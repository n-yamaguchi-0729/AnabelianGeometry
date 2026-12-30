/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FiniteGaloisSectionColimit
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleSeparated

/-!
# Faithful finite-stage sections

Every canonical finite Galois transition is a surjective map of spectra.
Actual sheaf separatedness therefore makes every transition injective,
and each finite stage embeds in the actual section colimit.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory Limits Opposite AlgebraicGeometry

namespace EtaleCohomology

variable (K : Type u) [Field K]
variable (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})

/-- Actual restrictions along canonical inclusions of finite Galois fields are injective. -/
theorem finiteGaloisSectionDiagram_map_injective
    {E L : FiniteGaloisIntermediateField K (AlgebraicClosure K)} (h : E ⟶ L) :
    Function.Injective ((finiteGaloisSectionDiagram K F).map h) := by
  let F₀ : Sheaf (Spec (.of K)).smallEtaleTopology (Type u) :=
    (sheafCompose (Spec (.of K)).smallEtaleTopology
      (forget AddCommGrpCat.{u})).obj F
  apply Stacks.EtaleCohomology.injective_smallEtaleSheafMap_of_surjective F₀
    ((finiteGaloisEtaleDiagram K).map h.op)
  change Function.Surjective
    (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h.le).toRingHom))
  intro x
  exact ⟨default, Subsingleton.elim _ _⟩

/-- Every finite-stage actual section embeds in the geometric section colimit. -/
theorem finiteGaloisSectionColimitι_injective
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K)) :
    Function.Injective (finiteGaloisSectionColimitι K F E) := by
  intro s t hst
  obtain ⟨M, h, g, heq⟩ := (finiteGaloisSectionColimit_eq_iff K F s t).mp hst
  have hh : h = g := Subsingleton.elim _ _
  subst g
  exact finiteGaloisSectionDiagram_map_injective K F h heq

end EtaleCohomology
