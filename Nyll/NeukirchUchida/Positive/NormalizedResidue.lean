/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.OrbitNormalization
public import Nyll.NeukirchUchida.Positive.ResidueWeight
public import Nyll.NeukirchUchida.Positive.WeightedNorm
public import Nyll.NeukirchUchida.Positive.ResidueKummerClasses
public import Nyll.NeukirchUchida.Positive.AperiodicResidue

/-! # Normalization of a matched residue embedding at a chosen coefficient action -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing GaloisCohomology

private theorem adjust_constants {Ω E : Type*} [Field Ω] [Field E]
    {p : ℕ} [Fact p.Prime] [CharP E p] [PerfectField E] {ρ e : Ω ≃+* Ω}
    (h : SameFrobeniusOrbit p ρ e) (f : Ω →+* E) (x : Ω) :
    orbitAdjustment p ρ e E (f (e x)) = f (ρ x) := by
  obtain ⟨m, r, he, hy⟩ := simultaneous_adjustments p e E (fun _ : Unit ↦ ρ)
  apply (iterateFrobeniusEquiv E p m).injective
  change orbitAdjustment p ρ e E (f (e x)) ^ p ^ m = f (ρ x) ^ p ^ m
  rw [hy () (f (e x)), ← map_pow f, ← map_pow f, he () h x]

variable {K L A B Ω : Type*} [Field K] [Field L] [Field A] [Field B] [Field Ω]
    [Algebra K A] [Algebra L B] {p d : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [IsAlgClosed Ω] [Algebra (ZMod p) Ω] [Algebra.IsAlgebraic (ZMod p) Ω]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    [CharP A p] [PerfectField A]
    (U : ValuationSubring A) (g : RingAut A)
    (P : DivisorMatch φ (U.comap g.toRingHom) p d)
    (a : Ω →+* A) (b : Ω →+* B) (e : Ω ≃+* Ω)

/-- The map on residue fields used for one factor of the norm. -/
def adjustedEmbedding : ResidueField P.W →+* ResidueField U :=
  have : CharP (ResidueField U) p := residue_charP _
  have := perfectField_residue p U
  (orbitAdjustment p (P.weight a b) e (ResidueField U)).toRingHom.comp
    ((ResidueField.map (U.comapHom g.toRingHom)).comp P.e.toRingHom)

/-- The same normalization on the valuation ring. -/
def adjustedResidue : P.W →+* ResidueField U :=
  (adjustedEmbedding U g P a b e).comp (residue P.W)

theorem adjustedResidue_apply (z : P.W) :
    letI : CharP (ResidueField U) p := residue_charP _
    letI := perfectField_residue p U
    adjustedResidue U g P a b e z =
      orbitAdjustment p (P.weight a b) e (ResidueField U) (conjugateResidue U g P z) :=
  rfl

/-- On the selected Frobenius orbit, the normalized map acts on any
constant fixed by this conjugate by the inverse of the selected action. -/
theorem adjustedResidue_constant (h : SameFrobeniusOrbit p (P.weight a b) e)
    (x : Ω) (hx : g (a x) = a x) (z : P.W) (hz : (z : B) = b (e x)) :
    adjustedResidue U g P a b e z = reduceConstants (ZMod p) a U x := by
  have : CharP (ResidueField U) p := residue_charP _
  have := perfectField_residue p U
  let f := (ResidueField.map (U.comapHom g.toRingHom)).comp
    (P.e.toRingHom.comp (reduceConstants (ZMod p) b P.W))
  have hz' : z = b.codRestrict P.W (constant_embedding_mem (ZMod p) b P.W) (e x) :=
    Subtype.ext hz
  rw [adjustedResidue_apply, hz']
  change orbitAdjustment p (P.weight a b) e (ResidueField U) (f (e x)) = _
  rw [adjust_constants h]
  change ResidueField.map (U.comapHom g.toRingHom)
    (P.e (reduceConstants (ZMod p) b P.W (P.weight a b x))) = _
  rw [P.weight_constants]
  unfold reduceConstants
  rw [RingHom.comp_apply, ResidueField.map_residue, RingHom.comp_apply]
  exact congrArg (residue U) (Subtype.ext hx)

theorem adjustedResidue_aperiodic {x : B} (hx : AperiodicResidue p P.W x)
    (z : P.W) (hz : (z : B) = x) : Aperiodic p (adjustedResidue U g P a b e z) := by
  obtain ⟨hm, hy⟩ := hx
  rw [show z = (⟨x, hm⟩ : P.W) from Subtype.ext hz]
  exact hy.map_embedding (adjustedEmbedding U g P a b e)

end Nyll.NeukirchUchida.Positive
