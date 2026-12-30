/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.LiftCoordinates
public import Nyll.NeukirchUchida.Positive.Rank.FullWitness

/-! # Residue dimension at a coarsening of a full valuation -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open Horizontal (ValueIndependent ValueBasis)

variable {K : Type*} [Field K] (k : Type*) [Field k] [Finite k] [Algebra k K]
    [Algebra.EssFiniteType k K] {d r e : ℕ} {T V : ValuationSubring K}

universe u

private theorem tower_dimension (k : Type*) (F R : Type u) [Field k] [Field F] [Field R]
    [Algebra k F]
    [Algebra.EssFiniteType k F] (h : AdmitsFiniteExtension F R) {e : ℕ}
    (he : Algebra.trdeg k F = e) :
    ∃ _ : Algebra k R, Algebra.EssFiniteType k R ∧ Algebra.trdeg k R = e := by
  obtain ⟨j, hj⟩ := h
  let _ : Algebra k R := ((algebraMap F R).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨inferInstance, Algebra.EssFiniteType.comp k F R, ?_⟩
  rw [← trdeg_add_eq k F, trdeg_eq_zero (R := F), add_zero, he]

private theorem residue_finite_type {R : ValuationSubring (ResidueField V)}
    {x : Fin r → Kˣ} {y : Fin e → (ResidueField V)ˣ}
    (hx : ValueIndependent V x) (hy : ValueIndependent R y)
    (hd : Algebra.trdeg k K = ↑(r + e)) :
    ∃ _ : Algebra k (ResidueField V), Algebra.EssFiniteType k (ResidueField V) ∧
      Algebra.trdeg k (ResidueField V) = e := by
  obtain ⟨F, hf, he, hv, hr⟩ := complementary_coordinates k hx hy hd
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp k F K
  exact tower_dimension k F (ResidueField V) (residue_degree_of_full_values F hx hr.le) he

/-- At every coarsening of a full valuation the residue field is
finitely generated. Its transcendence degree plus the integral
rank of the value lattice equals the ambient dimension. -/
theorem coarsening_residue (h : T ≤ V) (b : ValueBasis T d) (c : ValueBasis V r)
    (hd : Algebra.trdeg k K = d) :
    ∃ (e : ℕ) (_ : Algebra k (ResidueField V)), r + e = d ∧
      Algebra.EssFiniteType k (ResidueField V) ∧ Algebra.trdeg k (ResidueField V) = e := by
  obtain ⟨e, he, y, hy⟩ := residual_rank h b c
  obtain ⟨x, hx⟩ := basis_values c
  obtain ⟨j, hj, ht⟩ := residue_finite_type k ((hx 2).independent (by decide)) hy
    (hd.trans (congrArg Nat.cast he.symm))
  exact ⟨e, j, he, hj, ht⟩

variable {A : Type*} [Field A] [Algebra K A]
    {S U : ValuationSubring A}

local notation "B" => U.comap (algebraMap K A)

/-- The restriction of every coarsening to the original field
has complementary ranks, even over an imperfect field. -/
theorem coarsening_dimensions (h : S ≤ U)
    {x : Fin d → Kˣ} (hx : ValueIndependent (S.comap (algebraMap K A)) x)
    (hd : Algebra.trdeg k K = d) :
    ∃ (r e : ℕ) (_ : Algebra k (ResidueField B)), r + e = d ∧
      Nonempty (ValueBasis B r) ∧ Algebra.EssFiniteType k (ResidueField B) ∧
      Algebra.trdeg k (ResidueField B) = e := by
  obtain ⟨b⟩ := full_value_basis k hx hd.le
  obtain ⟨r, ⟨c⟩⟩ := coarsening_basis_at_level k h hx hd K
  have h' : S.comap (algebraMap K A) ≤ (B) := fun _ hf ↦ h hf
  obtain ⟨e, j, he, hf, ht⟩ := coarsening_residue k h' b c hd
  exact ⟨r, e, j, he, ⟨c⟩, hf, ht⟩

end Nyll.NeukirchUchida.Positive
