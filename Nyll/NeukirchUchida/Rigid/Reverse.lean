/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.FlagTransport
public import Nyll.NeukirchUchida.Rigid.NoRefinement

/-! # Recovering the reverse inclusion between decomposition groups -/

public section

namespace Nyll.NeukirchUchida.Rigid

open IsLocalRing Horizontal Nyll.NeukirchUchida.Cyclotomic

variable {K A L B Ω : Type*} [Field K] [Field A] [Field L] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {i : Ω →+* A} {j : Ω →+* B}
    (U : ValuationSubring A) (W : ValuationSubring B)
    [CharZero (ResidueField U)] [CharZero (ResidueField W)]
    [CharZero (ResidueField (U.comap (algebraMap K A)))]
    [Algebra.EssFiniteType ℚ (ResidueField (U.comap (algebraMap K A)))]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- No nontrivial horizontal valuation other than `U` can be preserved by
the decomposition group of a rank-one place with finitely generated residue. -/
theorem unique_horizontal [FinTrdeg ℚ K] (i : Ω →+* A) (hu : IsCoatom U)
    {V : ValuationSubring A} [CharZero (ResidueField V)] (hv : V ≠ ⊤)
    (hd : U.decompositionSubgroup K ≤ V.decompositionSubgroup K) : V = U := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : FinTrdeg ℚ A := FinTrdeg.trans ℚ K A
  obtain ⟨T, hT, hvt⟩ := exists_coarsening hv
  obtain ⟨s, hs, hp, -, n, hn⟩ := exists_conjugator i Nat.prime_two
    (RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup_isClosed K U)
    (open_image K i U)
  have hne : s ≠ 1 := fun he ↦ hn (fun z _ ↦ by rw [he, AlgEquiv.one_apply])
  have he := coatom_unique hp hne hu hT hs (decomposition_le hT hvt (hd hs))
  exact no_refinement (he.symm ▸ hvt) hd

/-- Recognition in the reverse direction also gives the full pro-2 part
of inertia at the second place. -/
theorem reverse_decomposition [Algebra.EssFiniteType ℚ K]
    (hu : IsCoatom U) (hd : ∀ g ∈ U.decompositionSubgroup K, φ g ∈ W.decompositionSubgroup L)
    (hv : ∀ p : ℕ, p.Prime → ∃ x : Lˣ, ¬ ∃ a : Lˣ, x * a ^ p ∈ (W.comap (algebraMap L B)).unitGroup)
    (h₄ : ∀ g : Gal(A/K), Fixes g 4) (h : Aligned φ i j) :
    (∀ g ∈ W.decompositionSubgroup L, φ.symm g ∈ U.decompositionSubgroup K) ∧
      ∀ t ∈ W.inertiaSubgroup L, IsPElement 2 t.val →
        ∃ s ∈ U.inertiaSubgroup K, s.val = φ.symm t.val := by
  have ho : IsOpen ((W.decompositionSubgroup L).map (constantsAction L j) : Set Gal(Ω/ℚ)) := by
    refine Subgroup.isOpen_mono ?_ (open_image K i U)
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨φ g, hd g hg, AlgEquiv.ext fun x ↦ ?_⟩
    obtain ⟨y, hy, hy'⟩ := h g x
    exact (j.injective ((constantsAction_apply L j _ x).trans hy')).trans
      (i.injective ((constantsAction_apply K i _ x).trans hy)).symm
  obtain ⟨V, hn, _, he, ht⟩ :=
    horizontal_inertia W j i φ.symm ho hv (fun g _ ↦ h₄ _)
  have hV : U.decompositionSubgroup K ≤ V.decompositionSubgroup K := by
    intro g hg
    simpa only [φ.symm_apply_apply] using he _ (hd g hg)
  obtain rfl := unique_horizontal U i hu hn hV
  exact ⟨he, ht⟩

end Nyll.NeukirchUchida.Rigid
