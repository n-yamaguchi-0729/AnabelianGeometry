/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Absolute.GeneratedNormal
public import Nyll.NeukirchUchida.Absolute.SolvableNormal

/-! # Intrinsic normal subgroups inside a geometric kernel -/

public section

universe u

open ProCGroups.FiniteGeneration

namespace Nyll.NeukirchUchida.Absolute

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [CharZero K]
    [Algebra.EssFiniteType ℚ K] [IsAlgClosure K A]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Any compact normal subgroup which is topologically finitely
generated or solvable dies under every continuous epimorphism to an
absolute Galois group of a finitely generated characteristic-zero field. -/
theorem normal_le_ker (p : G →* Gal(A/K)) (hp : Function.Surjective p) (hc : Continuous p)
    (N : Subgroup G) [hn : N.Normal] [CompactSpace N]
    (hN : TopologicallyFinitelyGenerated N ∨ Group.IsSolvable N) : N ≤ p.ker := by
  let f : N →ₜ* N.map p :=
    { toMonoidHom := (p.comp N.subtype).codRestrict _ fun n ↦ ⟨n.val, n.property, rfl⟩
      continuous_toFun := (hc.comp continuous_subtypeVal).subtype_mk _ }
  have hf : Function.Surjective f := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have : (N.map p).Normal := hn.map p hp
  apply N.map_eq_bot_iff.mp
  rcases hN with h | h
  · have : CompactSpace (N.map p) := Function.Surjective.compactSpace f.continuous_toFun hf
    exact eq_bot_of_topologicallyFinitelyGenerated _
      (topologicallyFinitelyGenerated_of_continuousSurjective f hf h)
  exact eq_bot_of_solvable _
    (Group.isSolvable_of_surjective (f := f.toMonoidHom) hf)

end Nyll.NeukirchUchida.Absolute
