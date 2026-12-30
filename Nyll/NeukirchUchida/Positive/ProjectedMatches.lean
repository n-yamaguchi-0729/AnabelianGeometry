/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ProjectedLevels
public import Nyll.NeukirchUchida.Positive.Rank.AnchoredSlices
public import Nyll.NeukirchUchida.Positive.GeometricBoundCriterion

/-! # Arithmetic realization from projected residue matches -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing
open Horizontal (GenericFamily)

universe u v w z

variable {K : Type u} {L : Type v} {A : Type w} {B : Type z}
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra (ZMod p) A]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L]

local notation "C" => algebraicClosure (ZMod p) A
local notation "I" => ℕ × C

/-- Construct the sheared slices and choose a generic ultrafilter.
The remaining input is a family of residue embeddings meeting the
projected product tests at every finite model. No choice of global
closure isomorphism or compatibility between product witnesses is
required. -/
theorem realization_of_projected_matches (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (ih : RealizationAt.{u, v, w, z} p (d + 1))
    (hK : Algebra.trdeg (ZMod p) K = ↑(d + 2))
    (hL : Algebra.trdeg (ZMod p) L = ↑(d + 2))
    (hp : ∀ (l : Ultrafilter I) (U : I → ValuationSubring A)
      (P : ∀ (g : RingAut A) i, DivisorMatch φ ((U i).comap g.toRingHom) p (d + 1)),
      (∀ i, IsDivisorial (ZMod p) ((U i).comap (algebraMap K A))) →
      GenericFamily l.toFilter U → (∀ g, GenericFamily l.toFilter (fun i ↦ (P g i).W)) →
      (∃ b : B, ∀ᶠ i in l, AperiodicResidue p (P 1 i).W b) →
      ∃ f : ∀ i, ResidueField (P 1 i).W →+* ResidueField (U i),
        ProjectedLevels p φ l U (fun i ↦ (P 1 i).W) f) :
    ∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b)) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed (ZMod p)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (ZMod p) K
  obtain ⟨r⟩ := Cardinal.mk_eq_nat_iff.mp (hs.cardinalMk_eq_trdeg.trans hK)
  let y : Fin (d + 2) → K := Subtype.val ∘ r.symm
  have hy : IsTranscendenceBasis (ZMod p)
      (Fin.cons (y 0) (Fin.tail y) : Fin (d + 2) → K) := by
    rw [Fin.cons_self_tail]
    exact hs.comp_equiv r.symm
  obtain ⟨U, P, h, hg, hw, ha⟩ := anchored_slices φ ih hK hL hy
  let F := (atTop : Filter ℕ).curry (cofinite : Filter C)
  have : NeBot F := by
    rw [← frequently_true_iff_neBot]
    apply (frequently_curry_iff _).mpr
    exact (Eventually.of_forall fun _ ↦ (frequently_true_iff_neBot _).mpr inferInstance).frequently
  let l := Ultrafilter.of F
  have hl : l.toFilter ≤ F := Ultrafilter.of_le _
  have hu (i : I) : IsDivisorial (ZMod p) ((U i).comap (algebraMap K A)) := by
    have he : (U i).comap (1 : RingAut A).toRingHom = U i := SetLike.ext fun _ ↦ Iff.rfl
    have h' := (P 1 i).left
    rwa [he] at h'
  have hr := ha l hl
  obtain ⟨f, hf⟩ := hp l U P hu (hg.mono hl) (fun g ↦ (hw g).mono hl) hr
  obtain ⟨e, _, he⟩ := equiv_of_projected_levels φ hl hg ((hw 1).mono hl) hK hL hy h f hr hf
  exact ⟨e, (realization_iff_geometric_bounds p φ e).mpr he⟩

end Nyll.NeukirchUchida.Positive
