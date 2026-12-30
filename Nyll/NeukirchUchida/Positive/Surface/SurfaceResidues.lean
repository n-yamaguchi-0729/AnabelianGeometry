/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.FlagCompatibility
public import Nyll.NeukirchUchida.Positive.Curve.Correspondence

/-! # Reconstruction of divisorial residue fields on a surface -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open scoped Horizontal

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (hd : Algebra.trdeg k K = 2)

local notation "Divs" k:max F:max E:max =>
  {V : ValuationSubring E // IsDivisorial k (V.comap (algebraMap F E))}

variable (u : Divs k K A)

local notation "w" => divisorialEquiv k l φ u

include hd in
/-- At every prolongation of a surface divisor, the prescribed
group isomorphism induces a unique equivariant residue field
isomorphism carrying the original residue fields onto each other. -/
theorem surface_residue_realization :
    ∃! e : ResidueField (w).val ≃+* ResidueField u.val, RealizesResidue φ u.val (w).val e := by
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  have := (residue_perfection_galois K u.val p).1
  have := (residue_perfection_galois L (w).val p).1
  have hd' : Algebra.trdeg k K = ↑(1 + 1 : ℕ) := by rw [hd]; norm_num
  obtain ⟨i, hi, he⟩ := u.property.residue hd'
  obtain ⟨j, hj, _⟩ := (w).property.2
  apply residue_pointed_unique p (divisorialEquiv_decomposition k l φ u)
    (divisorialEquiv_inertia k l φ u)
  exact pointed_of_curve k l (Or.inl (he.trans Nat.cast_one))

include hd in
/-- The same lift induces the correspondence of all rank-two
refinements on the residue curve. -/
theorem surface_residue_flags :
    let h₂ : Algebra.trdeg k K = ↑(2 : ℕ) := by simpa only [Nat.cast_ofNat] using hd
    ∃ e : ResidueField (w).val ≃+* ResidueField u.val, RealizesResidue φ u.val (w).val e ∧
      ∀ (s : {S : ValuationSubring A // ValueRankAtLeast K 2 S}) (h : s.val ≤ u.val),
        (fullRankEquiv k l φ h₂ s).val.residueValuationSubring (w).val
          ((divisorialEquiv_refinement k l φ h₂ s u).mp h) =
          (s.val.residueValuationSubring u.val h).comap e.toRingHom := by
  intro h₂
  obtain ⟨e, he, _⟩ := surface_residue_realization k l φ hd u
  exact ⟨e, he, fun s hs ↦
    flag_compatibility (k := k) (l := l) (φ := φ) (u := u) h₂ s hs he⟩

include hd in
/-- The bijection of the actual divisorial valuations on the two
surfaces pairs isomorphic function fields of curves. -/
theorem surface_divisor_residue (v : {V : ValuationSubring K // IsDivisorial k V}) :
    Nonempty (ResidueField (divisorialBaseEquiv k l φ v).val ≃+* ResidueField v.val) := by
  obtain ⟨a, ha⟩ := divisorAbove (A := A) k v
  obtain ⟨_, ⟨⟨e, _⟩, _⟩, _⟩ := surface_residue_realization k l φ hd a
  rw [← ha, ← divisorialBaseEquiv_restrict k l φ v a ha]
  exact ⟨e⟩

end Nyll.NeukirchUchida.Positive
