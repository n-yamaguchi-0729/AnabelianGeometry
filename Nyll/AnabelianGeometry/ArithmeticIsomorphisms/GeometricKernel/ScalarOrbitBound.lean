/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.ScalarOrbitBounds
public import Nyll.ProCGroups.Abelian.NormalCharacterTransport

/-! # Counting geometric eigencharacters by arithmetic orbits -/

public section

universe u v

open Function Module ProCGroups.Abelian
open scoped commutatorElement

namespace AnabelianGeometry.ArithmeticIsomorphisms

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Type v} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    {D E : Subgroup G} [D.Normal] [E.Normal]
    (hD : ∀ x y : G, ⁅x, y⁆ ∈ D) (hE : ∀ x y : G, ⁅x, y⁆ ∈ E)
    {a : G →* Kˣ} (haD : ∀ x : D, a x = 1) (ha : a ≠ 1)

include hD hE haD ha

/-- Compare an unrestricted residue hyperplane for the first geometric
kernel with the scalar-equivariant residues on the second. The latter
are taken on the cover where the weight becomes trivial, so ramified
orbits contribute zero. -/
theorem card_add_ramified_le
    {ι κ : Type*} [Finite ι] [Finite κ]
    (f : normalCharacterSpace D a →ₗ[K] (ι → K)) (L : (ι → K) →ₗ[K] K)
    (hf : L.ker ≤ f.range)
    {P : Type*} [Finite P] [SMul G P]
    (R : normalCharacterSpace (E ⊓ a.ker) a →ₗ[K] (P → K)) (hR : Injective R)
    (p : P → κ) (hp : Surjective p) (ht : ∀ x y, p x = p y → ∃ g : G, g • x = y)
    (b : G → K) (hb : ∀ v g x, R v (g • x) = b g * R v x)
    (s : Set κ) (hs : ∀ i ∈ s, ∃ x g, p x = i ∧ g • x = x ∧ b g ≠ 1) :
    Nat.card ι + Nat.card s ≤ Nat.card κ + 1 := by
  obtain ⟨g, hg⟩ : ∃ g : G, a g ≠ 1 := not_forall.mp fun h ↦ ha (MonoidHom.ext h)
  have hE' (x y : G) : ⁅x, y⁆ ∈ E ⊓ a.ker := by
    refine ⟨hE x y, ?_⟩
    change a ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  let e := normalCharacterSpace.changeKernelEquiv hD hE' haD
    (fun x : ↥(E ⊓ a.ker) ↦ x.property.2) g hg
  let := Fintype.ofFinite P
  have hi : Injective (R.comp e.toLinearMap) := hR.comp e.injective
  have : Module.Finite K (normalCharacterSpace D a) := Module.Finite.of_injective _ hi
  have h₁ := LinearMap.card_le_finrank_add_one_of_hyperplane f L hf
  have h₂ := LinearMap.finrank_add_card_le_of_orbit_stabilizers
    R hR p hp ht b hb s hs
  rw [← e.finrank_eq] at h₂
  exact (Nat.add_le_add_right h₁ _).trans (by
    rw [add_right_comm]
    exact Nat.add_le_add_right h₂ 1)

end AnabelianGeometry.ArithmeticIsomorphisms
