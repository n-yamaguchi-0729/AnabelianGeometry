module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.CuspidalInertia.AbelianCoverCuspFiber
public import Nyll.ProCGroups.InverseSystems.Basic

/-! # The inverse system of actual cusp labels on abelian covers -/

@[expose] public section

open ProCGroups ProCGroups.Abelian ProCGroups.InverseSystems
open EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.CuspidalInertia

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (U : ℕ → OpenSubgroup (TopologicalAbelianization G)) (hU : Antitone U) (I : Subgroup G)

/-- The finite stages of the cusp inverse limit carry their original cover
restriction maps, induced by retaining each group representative. -/
def abelianCoverCuspFiberSystem : InverseSystem (I := ℕ) where
  X n := DoubleCoset.Quotient
    (((U n : Subgroup (TopologicalAbelianization G)).comap
      (TopologicalAbelianization.mk G)) : Set G)
    (I : Set G)
  topologicalSpace _ := ⊥
  map hij := abelianCoverCuspFiberRestriction (Subgroup.comap_mono (hU hij))
  continuous_map _ := continuous_bot
  map_id _ := funext fun t => Quotient.inductionOn t (fun _ => rfl)
  map_comp _ _ := funext fun t => Quotient.inductionOn t (fun _ => rfl)

instance (n : ℕ) : DiscreteTopology ((abelianCoverCuspFiberSystem U hU I).X n) := ⟨rfl⟩

instance [CompactSpace G] (n : ℕ) : Finite ((abelianCoverCuspFiberSystem U hU I).X n) := by
  let J := (U n : Subgroup (TopologicalAbelianization G)) ⊔
    I.map (TopologicalAbelianization.mk G)
  have hopen : IsOpen (J : Set (TopologicalAbelianization G)) :=
    Subgroup.isOpen_mono le_sup_left (U n).isOpen'
  let : Finite (TopologicalAbelianization G ⧸ J) :=
    (subgroup_isOpen_iff_isClosed_finite_quotient.mp hopen).2
  exact Finite.of_equiv _ (abelianCoverCuspFiberEquiv (U n : Subgroup _) I).symm

/-- All stages use the same marked arithmetic conjugation. Consequently
its permutations commute with the original restriction maps. -/
theorem abelianCoverCuspFiberSystem_marked_commutes
    (e : G ≃* G) (a : G)
    (hH : ∀ n, (((U n : Subgroup (TopologicalAbelianization G)).comap
      (TopologicalAbelianization.mk G)).map e.toMonoidHom) =
      (U n : Subgroup (TopologicalAbelianization G)).comap (TopologicalAbelianization.mk G))
    (hI : (I.map e.toMonoidHom).map (MulAut.conj a).toMonoidHom = I) :
    let S := abelianCoverCuspFiberSystem U hU I
    let f (n : ℕ) : Equiv.Perm (S.X n) := markedCoverDoubleCosetEquiv e _ _ I I a (hH n) hI
    ∀ i j (hij : i ≤ j) (t : S.X j), S.map hij (f j t) = f i (S.map hij t) := by
  intro S f i j hij t
  refine Quotient.inductionOn t ?_
  intro g
  rfl

end AnabelianGeometry.CuspidalInertia
