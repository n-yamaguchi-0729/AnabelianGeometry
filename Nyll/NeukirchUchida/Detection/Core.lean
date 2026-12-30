/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Detection.Class
public import Nyll.NeukirchUchida.Detection.Near

/-!
# Elements forced into the support of a local class
-/

@[expose] public section

open Filter
open scoped Topology

namespace Nyll.NeukirchUchida.Detection

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- An element lying in every open subgroup of index prime to `p`. -/
def InCore (p : ℕ) (x : G) : Prop :=
  ∀ U : OpenSubgroup G, ¬ p ∣ U.toSubgroup.index → x ∈ U

variable {p : ℕ} {x : G}

theorem InCore.map {H : Type*} [Group H] [TopologicalSpace H] (hx : InCore p x)
    (f : G →* H) (hc : Continuous f) (hf : Function.Surjective f) : InCore p (f x) := by
  intro U hU
  let V : OpenSubgroup G := ⟨U.toSubgroup.comap f, U.isOpen.preimage hc⟩
  exact hx V (by rwa [show V.toSubgroup.index = U.toSubgroup.index from
    U.toSubgroup.index_comap_of_surjective hf])

variable [IsTopologicalGroup G]

theorem InCore.conj (hx : InCore p x) (g : G) : InCore p (g * x * g⁻¹) :=
  hx.map (MulAut.conj g).toMonoidHom
    (show Continuous fun y ↦ g * y * g⁻¹ by fun_prop) (MulAut.conj g).surjective

variable [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem InCore.mem_of_nonboundary (hx : InCore p x) {S : Subgroup G}
    (hS : IsClosed (S : Set G)) {c : G → G → ZMod p}
    (hk : ∀ U : OpenSubgroup G, p ∣ U.toSubgroup.index → Boundary (fun a b : U ↦ c a b))
    (hn : ¬ Boundary (fun a b : S ↦ c a b)) : x ∈ S := by
  apply limit_mem (D := S) hS (l := atBot) le_rfl (f := fun _ ↦ x) tendsto_const_nhds
  refine Eventually.of_forall fun U ↦ hx _ fun hd ↦ hn ?_
  exact Boundary.restrict (c := c) (hk _ hd) (le_near S U)

end Nyll.NeukirchUchida.Detection
