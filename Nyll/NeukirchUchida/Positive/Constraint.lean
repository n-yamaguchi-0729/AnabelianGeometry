/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.PerfectPoints
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Bounding the images of coordinates by fixed Fermat orbits -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IntermediateField

variable {ι K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {k : Type*} [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    {p : ℕ} [Fact p.Prime] [CharP k p]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {u : Ultrafilter ι} {f : ι → B ≃+* A}

omit [IsAlgClosure K A] in
/-- The stabilizers of two elements contain the image of the subgroup
fixing some finite extension of the original field. This works over an
imperfect base as well. -/
private theorem common_stabilizer (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (x y : B) :
    ∃ F : IntermediateField K A, FiniteDimensional K F ∧
      ∀ g : Gal(A/F), φ (g.restrictScalars K) x = x ∧ φ (g.restrictScalars K) y = y := by
  let E := adjoin L ({x, y} : Set B)
  have : FiniteDimensional L E := finiteDimensional_adjoin
    (fun b _ ↦ Algebra.IsIntegral.isIntegral b)
  have h := IsOpen.preimage φ.continuous E.fixingSubgroup_isOpen
  obtain ⟨F, hF, hs⟩ := (krullTopology_mem_nhds_one_iff K A _).mp
    (h.mem_nhds (show (1 : Gal(A/K)) ∈ φ ⁻¹' (E.fixingSubgroup : Set Gal(B/L)) by
      rw [Set.mem_preimage, map_one]; exact E.fixingSubgroup.one_mem))
  refine ⟨F, hF, fun g ↦ ?_⟩
  have hg : g.restrictScalars K ∈ F.fixingSubgroup :=
    (mem_fixingSubgroup_iff _ _).mpr (fun a ha ↦ g.commutes (⟨a, ha⟩ : F))
  have he := (mem_fixingSubgroup_iff E (φ (g.restrictScalars K))).mp (hs hg)
  exact ⟨he x (subset_adjoin _ _ (Or.inl rfl)), he y (subset_adjoin _ _ (Or.inr rfl))⟩

include k in
/-- An arbitrary coordinate on the line is the image of a Fermat point.
The two coordinates of this point eventually lie in the perfection of
a fixed finite extension. The finite-orbit theorem therefore constrains
the original coordinate to one Frobenius orbit along an ultrafilter. -/
theorem eventually_related_of_stabilizers
    (hf : ∀ b : B, ∀ᶠ i in (u : Filter ι), ∀ g : Gal(A/K), φ g b = b → g (f i b) = f i b)
    (z : B) : ∃ a : A, ∀ᶠ i in (u : Filter ι), Related p (f i z) a := by
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq z (Nat.succ_pos (p ^ 2))
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (1 - z) (Nat.succ_pos (p ^ 2))
  obtain ⟨F, hF, he⟩ := common_stabilizer φ x y
  let := ((algebraMap K F).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := Algebra.EssFiniteType.comp k K F
  have : CharP F p := charP_of_injective_ringHom (algebraMap k F).injective p
  have : IsAlgClosure F A := ⟨IsAlgClosure.isAlgClosed K,
    Algebra.IsAlgebraic.tower_top (K := K) F⟩
  obtain ⟨s, hs, h⟩ := Fermat.finite_perfect k F A p
  have ht : ∀ᶠ i in (u : Filter ι), ∃ a ∈ s, Related p (f i z) a := by
    filter_upwards [hf x, hf y] with i hi hj
    have h₁ : f i x ∈ perfectClosure F A := by
      rw [mem_perfection_iff_fixed]
      intro g
      exact hi (g.restrictScalars K) (he g).1
    have h₂ : f i y ∈ perfectClosure F A := by
      rw [mem_perfection_iff_fixed]
      intro g
      exact hj (g.restrictScalars K) (he g).2
    rw [← hx, map_pow]
    apply h _ h₁ _ h₂
    rw [← map_pow, ← map_pow, hx, hy, ← map_add, add_sub_cancel, map_one]
  obtain ⟨a, -, ha⟩ := (Ultrafilter.eventually_exists_mem_iff hs).mp ht
  exact ⟨a, ha⟩

include k in
/-- Eventual equivariance yields the same orbit bound by preserving
the stabilizers of the two Fermat coordinates. -/
theorem eventually_related
    (hf : ∀ b : B, ∀ᶠ i in (u : Filter ι), ∀ g : Gal(A/K), f i (φ g b) = g (f i b))
    (z : B) : ∃ a : A, ∀ᶠ i in (u : Filter ι), Related p (f i z) a := by
  refine eventually_related_of_stabilizers (k := k) (φ := φ) ?_ z
  intro b
  filter_upwards [hf b] with i hi
  intro g hg
  exact (hi g).symm.trans (congrArg (f i) hg)

end Nyll.NeukirchUchida.Positive
