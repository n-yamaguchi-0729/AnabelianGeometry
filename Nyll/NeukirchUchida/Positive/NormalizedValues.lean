/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.NormalizedResidue
public import Nyll.NeukirchUchida.Horizontal.GermField

/-! # Evaluating normalized factors and their translates -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing GaloisCohomology
open Horizontal (specialize specialize_mem specialize_sub)

variable {K L A B Ω : Type*} [Field K] [Field L] [Field A] [Field B] [Field Ω]
    [Algebra K A] [Algebra L B] {p d : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [IsAlgClosed Ω] [Algebra (ZMod p) Ω] [Algebra.IsAlgebraic (ZMod p) Ω]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    [CharP A p] [PerfectField A]
    (U : ValuationSubring A) (g : RingAut A)
    (P : DivisorMatch φ (U.comap g.toRingHom) p d)
    (a : Ω →+* A) (b : Ω →+* B) (e : Ω ≃+* Ω)

/-- Specialize at the matched place and adjust to a fixed Frobenius
representative. The default at a pole has no effect on generic families. -/
def normalizedValue : B → ResidueField U :=
  specialize P.W (adjustedResidue U g P a b e)

theorem normalizedValue_of_mem {x : B} (hx : x ∈ P.W) :
    normalizedValue U g P a b e x =
      adjustedEmbedding U g P a b e (residue P.W ⟨x, hx⟩) :=
  specialize_mem P.W _ hx

theorem normalizedValue_aperiodic {x : B} (hx : AperiodicResidue p P.W x) :
    Aperiodic p (normalizedValue U g P a b e x) := by
  obtain ⟨hm, hy⟩ := hx
  rw [normalizedValue_of_mem U g P a b e hm]
  exact hy.map_embedding _

theorem normalizedValue_sub_constant (h : SameFrobeniusOrbit p (P.weight a b) e)
    {x : B} (hx : x ∈ P.W) (c : Ω) (hc : g (a c) = a c) :
    normalizedValue U g P a b e (x - b (e c)) =
      normalizedValue U g P a b e x - reduceConstants (ZMod p) a U c := by
  have hm := constant_embedding_mem (ZMod p) b P.W (e c)
  unfold normalizedValue
  rw [specialize_sub _ _ hx hm, specialize_mem _ _ hm,
    adjustedResidue_constant U g P a b e h c hc _ rfl]

theorem normalizedValue_unit (x : Bˣ) (hx : x ∈ P.W.unitGroup) :
    letI : CharP (ResidueField U) p := residue_charP _
    letI := perfectField_residue p U
    normalizedValue U g P a b e (x : B) = orbitAdjustment p (P.weight a b) e
      (ResidueField U) (conjugateResidue U g P (P.W.unitGroupMulEquiv ⟨x, hx⟩ : P.W)) := by
  have hm : (x : B) ∈ P.W := (P.W.unitGroupMulEquiv ⟨x, hx⟩).val.property
  rw [normalizedValue, specialize_mem P.W _ hm]
  exact adjustedResidue_apply U g P a b e _

end Nyll.NeukirchUchida.Positive
