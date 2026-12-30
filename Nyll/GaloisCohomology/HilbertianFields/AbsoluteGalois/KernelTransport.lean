/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.KernelRecognition
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups
import Nyll.ProCGroups.Completion.DenseQuotients

/-!
# Transport of the largest finitely generated closed normal subgroup

The recognition property is intrinsic. In particular it gives
invariance under continuous automorphisms without any hypothesis
that the automorphisms respect a chosen projection.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups ProCGroups.FiniteGeneration

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {N : Subgroup G} {M : Subgroup H}

/-- Once a largest topologically finitely generated closed normal
subgroup exists, it also contains every topologically finitely
generated normal subgroup which is not assumed closed. -/
theorem le_of_isGreatest (hN : IsGreatest (finitelyGeneratedClosedNormals G) N)
    {U : Subgroup G} [U.Normal] (hU : TopologicallyFinitelyGenerated U) :
    U ≤ N :=
  U.le_topologicalClosure.trans
    (hN.2 ⟨Subgroup.is_normal_topologicalClosure _, Subgroup.isClosed_topologicalClosure _,
      finitelyGenerated_topologicalClosure hU⟩)

/-- A dense continuous homomorphism carries any topologically finitely
generated normal subgroup into the largest topologically finitely
generated closed normal subgroup of the target. -/
theorem map_le_of_isGreatest (f : G →ₜ* H) (hf : DenseRange f)
    [N.Normal] (hN : TopologicallyFinitelyGenerated N)
    (hM : IsGreatest (finitelyGeneratedClosedNormals H) M) :
    N.map f.toMonoidHom ≤ M := by
  apply (N.map f.toMonoidHom).le_topologicalClosure.trans
  exact hM.2 ⟨Completion.normal_closure_map f.toMonoidHom hf N,
    Subgroup.isClosed_topologicalClosure _,
    finitelyGenerated_topologicalClosure (topologicallyFinitelyGenerated_of_continuousSurjective
      _ (subgroupImage_surjective f N) hN)⟩

/-- An isomorphism identifies the largest topologically finitely
generated closed normal subgroups. -/
theorem map_eq_of_isGreatest (e : G ≃ₜ* H)
    (hN : IsGreatest (finitelyGeneratedClosedNormals G) N)
    (hM : IsGreatest (finitelyGeneratedClosedNormals H) M) :
    N.map e.toMulEquiv.toMonoidHom = M := by
  have : N.Normal := hN.1.1
  have : M.Normal := hM.1.1
  refine le_antisymm (map_le_of_isGreatest e.toContinuousMonoidHom
    e.surjective.denseRange hN.1.2.2 hM) ?_
  intro y hy
  have h := map_le_of_isGreatest e.symm.toContinuousMonoidHom
    e.symm.surjective.denseRange hM.1.2.2 hN
  exact ⟨e.symm y, h ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

/-- The largest topologically finitely generated closed normal
subgroup is preserved by all continuous automorphisms. -/
theorem topologicallyCharacteristic_of_isGreatest
    (hN : IsGreatest (finitelyGeneratedClosedNormals G) N) : N.TopologicallyCharacteristic :=
  Subgroup.topologicallyCharacteristic_iff_map_eq.mpr fun e ↦ map_eq_of_isGreatest e hN hN

end HilbertianFields
