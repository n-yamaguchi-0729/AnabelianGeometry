/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.RefinedInertia
public import Nyll.NeukirchUchida.Positive.Rank.DivisorBase

/-! # Compatibility of pointed specialization with all flags -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open scoped Horizontal

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {U S : ValuationSubring A} {W T : ValuationSubring B}
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {e : ResidueField W ≃+* ResidueField U}

private theorem inertia_of_residue_realization (he : RealizesResidue φ U W e)
    (hD : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (hI : ∀ g : Gal(A/K), g ∈ S.inertiaSubgroupIn K ↔ φ g ∈ T.inertiaSubgroupIn L)
    (hs : S ≤ U) (ht : T ≤ W) (hw : IsCoatom W) {P : ValuationSubring B} (hp : P ≤ W)
    (hP : P.residueValuationSubring W hp = (S.residueValuationSubring U hs).comap e.toRingHom) :
    T.inertiaSubgroupIn L ≤ P.inertiaSubgroupIn L := by
  intro g hg
  obtain ⟨r, _, hr⟩ := (T.mem_inertiaSubgroupIn_iff L).mp hg
  have hg' : g ∈ W.decompositionSubgroup L := hr ▸ Rigid.decomposition_le hw ht r.property
  let t : W.decompositionSubgroup L := ⟨g, hg'⟩
  let s : U.decompositionSubgroup K := ⟨φ.symm g, (hD _).mpr (by rwa [φ.apply_symm_apply])⟩
  have heq : t.val = φ s.val := (φ.apply_symm_apply g).symm
  apply (residual_inertia hp t).mpr
  rw [hP]
  apply he.inertia s t heq
  apply (residual_inertia hs s).mp
  exact (hI (φ.symm g)).mpr (by rwa [φ.apply_symm_apply])

variable [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L] {d : ℕ}
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]

local notation "Divs" k:max F:max E:max =>
  {V : ValuationSubring E // IsDivisorial k (V.comap (algebraMap F E))}

variable (φ) (u : Divs k K A)

local notation "w" => divisorialEquiv k l φ u

/-- Every full refinement specializes according to the residue
field isomorphism. This follows from inertia rigidity upstairs,
with no reconstruction hypothesis in the next residue dimension. -/
theorem flag_compatibility (hd : Algebra.trdeg k K = d)
    (s : {S : ValuationSubring A // ValueRankAtLeast K d S}) (hs : s.val ≤ u.val)
    {f : ResidueField (w).val ≃+* ResidueField u.val}
    (hf : RealizesResidue φ u.val (w).val f) :
    (fullRankEquiv k l φ hd s).val.residueValuationSubring (w).val
      ((divisorialEquiv_refinement k l φ hd s u).mp hs) =
      (s.val.residueValuationSubring u.val hs).comap f.toRingHom := by
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  obtain ⟨P, hP, he⟩ := realizes_residual_valuation (w).val
    ((s.val.residueValuationSubring u.val hs).comap f.toRingHom)
  have ht := (divisorialEquiv_refinement k l φ hd s u).mp hs
  have hi := inertia_of_residue_realization hf (divisorialEquiv_decomposition k l φ u)
    (fullRankEquiv_inertia k l φ hd s) hs ht (w).property.coatom hP he
  obtain ⟨x, hx⟩ := (fullRankEquiv k l φ hd s).property
  have h := eq_of_full_inertia_le (p := p) l hx (trdeg_nat_of_iso k l φ hd) hi
  subst P
  exact he

end Nyll.NeukirchUchida.Positive
