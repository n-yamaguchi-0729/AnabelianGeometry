/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.DecompositionInertia
public import Nyll.NeukirchUchida.Horizontal.DivisorResidue
public import Nyll.NeukirchUchida.Horizontal.PlaceEven
public import Nyll.NeukirchUchida.Rigid.Reverse
public import Nyll.NeukirchUchida.Rigid.UnitRadical

/-! # Matching the decomposition groups of horizontal divisors -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open WithZero IsLocalRing ValuationSubring AlgebraicCurve Rigid Nyll.NeukirchUchida.Cyclotomic

variable {K L A B Ω : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Algebra.EssFiniteType ℚ K]
    [Algebra.EssFiniteType ℚ L] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {i : Ω →+* A} {j : Ω →+* B} {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {U S : ValuationSubring A} {W T : ValuationSubring B} {d : ℕ}

omit [Algebra.EssFiniteType ℚ K] in
private theorem image_refinement (i : Ω →+* A)
    [CharZero (ResidueField S)]
    [NumberField (ResidueField (S.comap (algebraMap K A)))]
    (hu : IsCoatom U) (hw : IsCoatom W) (hs : S ≤ U) (ht : T ≠ ⊤)
    (hd : ∀ g ∈ U.decompositionSubgroup K, φ g ∈ W.decompositionSubgroup L)
    (hd' : ∀ g ∈ S.decompositionSubgroup K, φ g ∈ T.decompositionSubgroup L) : T ≤ W := by
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  have : FinTrdeg ℚ B := FinTrdeg.trans ℚ L B
  obtain ⟨V, hv, htv⟩ := exists_coarsening ht
  obtain ⟨s, hs', hp, -, n, hn⟩ := exists_conjugator i Nat.prime_two
    (RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup_isClosed K S)
    (open_image K i S)
  have hne : φ s ≠ 1 := fun he ↦ hn (fun z _ ↦ by
    rw [φ.injective (he.trans (map_one φ).symm), AlgEquiv.one_apply])
  have he := coatom_unique (hp.map φ) hne hv hw (decomposition_le hv htv (hd' _ hs'))
    (hd _ (decomposition_le hu hs hs'))
  exact he ▸ htv

omit [IsAlgClosure K A] [Algebra.EssFiniteType ℚ K] in
private theorem divisible_test {v : Valuation K ℤᵐ⁰} (hv : IsHorizontalDivisor v)
    (he : S.comap (algebraMap K A) ≤ v.valuationSubring) (p : ℕ) (hp : p.Prime) :
    ∃ x : Kˣ, ¬ ∃ a : Kˣ, x * a ^ p ∈ (S.comap (algebraMap K A)).unitGroup := by
  have ht := hv.2.1
  have : v.IsNontrivial := by
    obtain ⟨x, hx⟩ := hv.1 (WithZero.exp 1)
    refine ⟨x, hx.trans_ne exp_ne_zero, ?_⟩
    rw [hx, ← exp_zero, Ne, exp_inj]
    exact one_ne_zero
  let w : Place ℚ K := ⟨v.valuationSubring, fun a ↦ (v.mem_valuationSubring_iff _).mpr
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one v a), (discrete_coatom hv.1).1,
    v.valuationSubring_isPrincipalIdealRing⟩
  obtain ⟨x, hx⟩ := indivisible_of_refinement _ w he
  exact ⟨x, hx p hp.one_lt⟩

/-- At equal transcendence degree a horizontal divisor has a rank-one image
with decomposition group exactly the prescribed group. A full refinement
controls the value group of that image and the dimension of its residue. -/
theorem Aligned.divisor (h : Aligned φ i j) (h₄ : ∀ g : Gal(B/L), Fixes g 4)
    {v : Valuation K ℤᵐ⁰} (hv : IsHorizontalDivisor v)
    (he : U.comap (algebraMap K A) = v.valuationSubring)
    (hK : Algebra.trdeg ℚ K = ↑(d + 1)) (hL : Algebra.trdeg ℚ L = ↑(d + 1)) :
    ∃ W : ValuationSubring B, IsCoatom W ∧ MatchesDecomposition φ U W ∧
      Nonempty (ValueBasis (W.comap (algebraMap L B)) 1) ∧
      ∃ _ : CharZero (ResidueField (W.comap (algebraMap L B))),
        Algebra.EssFiniteType ℚ (ResidueField (W.comap (algebraMap L B))) ∧
        Algebra.trdeg ℚ (ResidueField (W.comap (algebraMap L B))) = d := by
  obtain ⟨hc, hf, -⟩ := hv.restriction he hK
  have : CharZero (ResidueField U) := charZero_of_injective_algebraMap
    (algebraMap (ResidueField (U.comap (algebraMap K A))) (ResidueField U)).injective
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  have hu : IsCoatom U := coatom_of_restriction (K := K) (he.symm ▸ discrete_coatom hv.1)
  obtain ⟨W, hw, hcW, hd⟩ := horizontal_image U i j φ (open_image K i U)
    (divisible_test hv he.le) (fun _ _ ↦ h₄ _)
  obtain ⟨S, hs, hn, x, hx⟩ := divisor_refinement hv he hK
  have : CharZero (ResidueField S) := charZero_of_injective_algebraMap
    (algebraMap (ResidueField (S.comap (algebraMap K A))) (ResidueField S)).injective
  have hle : S.comap (algebraMap K A) ≤ v.valuationSubring := by
    rw [← he]
    exact fun _ hy ↦ hs hy
  obtain ⟨T, ht, hcT, hd', hi⟩ := horizontal_inertia S i j φ (open_image K i S)
    (divisible_test hv hle) (fun _ _ ↦ h₄ _)
  have htw := image_refinement i hu hw hs ht hd hd'
  have hi' : SendsDyadic φ S T := fun _ hg n _ hy hz ↦ fixes_unit_radical hi hg hy (n := n) hz
  obtain ⟨y, hy⟩ := hi'.values hx
  have htw' : T.comap (algebraMap L B) ≤ W.comap (algebraMap L B) := fun _ hz ↦ htw hz
  have hc' := RingHom.charZero
    (algebraMap (ResidueField (W.comap (algebraMap L B))) (ResidueField W))
  have := RingHom.charZero
    (algebraMap (ResidueField (T.comap (algebraMap L B))) (ResidueField T))
  obtain ⟨r, ⟨b⟩⟩ := hy.valueBasis hL.le htw' (RingHom.id L)
  change ValueBasis (W.comap (algebraMap L B)) r at b
  have hnt : W.comap (algebraMap L B) ≠ ⊤ := mt (eq_top_of_comap_eq_top W) hw.1
  obtain ⟨a, ha⟩ := b.indivisible hnt
  obtain ⟨hr, hir⟩ := reverse_decomposition U W φ hu hd
    (fun p hp ↦ ⟨a, ha p hp.one_lt⟩) (fun g ↦ (h.fixes_iff _ 4).mp (h₄ (φ g))) h
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have hir' : SendsDyadic φ.symm W U :=
    fun _ hg n _ hu he ↦ fixes_unit_radical hir hg hu (n := n) he
  obtain rfl := b.rank_one hw.1 hir' he
  refine ⟨W, hw, fun g ↦ ⟨fun hg ↦ ?_, hd g⟩, ⟨b⟩, hc', b.divisor_residue hnt htw' hy hL⟩
  simpa only [φ.symm_apply_apply] using hr _ hg

end Nyll.NeukirchUchida.Horizontal
