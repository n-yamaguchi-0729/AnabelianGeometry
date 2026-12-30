/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Adjustment
public import Nyll.NeukirchUchida.Horizontal.ResidueQuotient

/-! # An exact conjugation law in the absolute Galois group -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing
open Nyll.NeukirchUchida.Cyclotomic
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped Topology Horizontal

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsGalois K A]
    {U : ValuationSubring A}

private theorem compact_inertia (K : Type*) [Field K] [Algebra K A] [IsGalois K A]
    (U : ValuationSubring A) : CompactSpace (U.inertiaSubgroup K) := by
  have := Horizontal.compact_decomposition K U
  have := Horizontal.normal_residueField K U
  have : T2Space Gal(ResidueField U / ResidueField (U.comap (algebraMap K A))) :=
    krullTopology_t2
  rw [← Horizontal.residueAction_ker]
  exact isCompact_iff_compactSpace.mp (isClosed_eq
    (Horizontal.residueAction_continuous K U) continuous_const).isCompact

/-- A compact family of Galois elements meeting the fixing subgroup of
 every finite normal level contains the identity. -/
theorem compact_fixed_levels {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : X → Gal(A/K)) (hf : Continuous f)
    (h : ∀ E : FiniteGaloisIntermediateField K A, ∃ a, ∀ x ∈ E.toIntermediateField, f a x = x) :
    ∃ a, f a = 1 := by
  choose c hc using h
  let l := Ultrafilter.of (atTop : Filter (FiniteGaloisIntermediateField K A))
  let a := (l.map c).lim
  have ha : Tendsto c (l : Filter _) (𝓝 a) := (l.map c).le_nhds_lim
  refine ⟨a, AlgEquiv.ext fun x ↦ ?_⟩
  let J : OpenSubgroup Gal(A/K) :=
    ⟨MulAction.stabilizer Gal(A/K) x, stabilizer_isOpen_of_isIntegral _⟩
  change f a ∈ J
  apply J.isClosed.mem_of_tendsto (hf.continuousAt.tendsto.comp ha)
  let D := FiniteGaloisIntermediateField.adjoin K {x}
  have hl : (l : Filter (FiniteGaloisIntermediateField K A)) ≤ atTop := Ultrafilter.of_le _
  filter_upwards [(eventually_ge_atTop D).filter_mono hl] with E hE
  exact hc E x (hE (FiniteGaloisIntermediateField.subset_adjoin K _ (Set.mem_singleton _)))

private theorem test_levels {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : X → U.decompositionSubgroup K) (hf : Continuous f)
    (h : ∀ E : FiniteGaloisIntermediateField K A, ∃ a, levelD E U (f a) = 1) :
    ∃ a, f a = 1 := by
  have h' (E : FiniteGaloisIntermediateField K A) :
      ∃ a, ∀ x ∈ E.toIntermediateField, (f a).val x = x := by
    obtain ⟨a, ha⟩ := h E
    refine ⟨a, fun x hx ↦ ?_⟩
    have he := levelD_apply E U (f a) ⟨x, hx⟩
    rw [ha] at he
    exact he.symm
  obtain ⟨a, ha⟩ := compact_fixed_levels (fun x ↦ (f x).val) (continuous_subtypeVal.comp hf) h'
  exact ⟨a, Subtype.ext ha⟩

private theorem continuous_difference {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    (H : Subgroup G) (a b g : G) :
    Continuous (fun u : H ↦ a * (u.val * g * b * (u.val * g)⁻¹)) := by
  have hc : Continuous (fun u : H ↦ u.val * g) := continuous_subtypeVal.mul continuous_const
  exact continuous_const.mul ((hc.mul continuous_const).mul hc.inv)

/-- A single correction works simultaneously on all finite Galois
subextensions. It leaves the given residue action unchanged. -/
theorem correct_conjugator {p ℓ q : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    [CharP (ResidueField U) p] (hne : ℓ ≠ p) (g : U.decompositionSubgroup K)
    (t : U.inertiaSubgroup K) (ht : IsPElement ℓ t.val.val)
    (h : ∀ (n : ℕ) (z : ResidueField U), z ^ ℓ ^ n = 1 → residueAction K U g z = z ^ q) :
    ∃ s : U.decompositionSubgroup K, residueAction K U s = residueAction K U g ∧
      s.val * t.val.val * s.val⁻¹ = t.val.val ^ q := by
  have := compact_inertia K U
  let f (u : U.inertiaSubgroup K) := (t.val ^ q)⁻¹ * (u.val * g * t.val * (u.val * g)⁻¹)
  have hf : Continuous f := continuous_difference (U.inertiaSubgroup K) (t.val ^ q)⁻¹ t.val g
  have hh (E : FiniteGaloisIntermediateField K A) : ∃ u, levelD E U (f u) = 1 := by
    obtain ⟨c, hc⟩ := level_correction hne g t ht h E
    refine ⟨c, ?_⟩
    unfold f
    rw [map_mul, hc, map_inv, inv_mul_cancel]
  obtain ⟨a, ha⟩ := test_levels f hf hh
  refine ⟨a.val * g, ?_, ?_⟩
  · rw [map_mul, show residueAction K U a.val = 1 from a.property, one_mul]
  have he : (a.val * g) * t.val * (a.val * g)⁻¹ = t.val ^ q := (inv_mul_eq_one.mp ha).symm
  exact congrArg Subtype.val he

end Nyll.NeukirchUchida.Positive
