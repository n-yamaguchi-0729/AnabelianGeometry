/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.SingleValue
public import Nyll.NeukirchUchida.Positive.Rank.PoleBound

/-! # Reconstruction by independent lifts with bounded poles -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {d : ℕ}

local notation "D" => {U : ValuationSubring A // IsDivisorial (ZMod p) (U.comap (algebraMap K A))}
local notation "w" u:max =>
  (Subtype.val (divisorialEquiv (ZMod p) (ZMod p) φ u) : ValuationSubring B)

/-- Two independent systems of lifts, each required only to avoid
new poles and to realize a single residue orbit, give a realization
with the chosen normalization. -/
theorem realization_of_pole_bounds (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2 : ℕ))
    (v : D) (f : ResidueField (w v) ≃+* ResidueField v.val)
    (h : LiftsWithPoleBound p (fun u : D ↦ u.val) (fun u : D ↦ w u) v f)
    (h' : LiftsWithPoleBound p (fun u : D ↦ w u) (fun u : D ↦ u.val) v f.symm) :
    ∃ e : B ≃+* A, (∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ∧
      ∀ b, AperiodicResidue p (w v) b → MatchesReduction p f b (e b) 0 0 := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  let _ : Algebra (ZMod p) B := ((algebraMap L B).comp (algebraMap (ZMod p) L)).toAlgebra
  have : IsScalarTower (ZMod p) L B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : CharP B p := charP_of_injective_ringHom (algebraMap (ZMod p) B).injective p
  have hW (V : ValuationSubring B) (hv : IsDivisorial (ZMod p) (V.comap (algebraMap L B))) :
      ∃ u : D, w u = V := by
    obtain ⟨u, hu⟩ := (divisorialEquiv (ZMod p) (ZMod p) φ).surjective ⟨V, hv⟩
    exact ⟨u, congrArg Subtype.val hu⟩
  apply realization_of_support p φ hd v f
  intro b hb
  obtain ⟨a, ha, hf⟩ := h.exact_lift hb
  exact ⟨a, h'.pole_iff (ZMod p) hW hb ha hf, hf⟩

/-- In dimensions at least two, compare individual Frobenius orbits
at a fixed divisor, subject to a one-sided bound on poles in each
direction. No compatibility of choices of lifts is needed. -/
theorem realization_iff_pole_bounds (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2 : ℕ)) (v : D) :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∃ f : ResidueField (w v) ≃+* ResidueField v.val,
        LiftsWithPoleBound p (fun u : D ↦ u.val) (fun u : D ↦ w u) v f ∧
        LiftsWithPoleBound p (fun u : D ↦ w u) (fun u : D ↦ u.val) v f.symm := by
  constructor
  · rintro ⟨e, he⟩
    have h := (realization_iff_divisors (ZMod p) (ZMod p) φ e).mp he
    obtain ⟨f, hf⟩ := pullback_residue_equiv e v.val (w v) (h v)
    have hm (b : B) (u : D) : b ∈ w u ↔ e b ∈ u.val := by
      rw [h u]
      exact Iff.rfl
    have ht (b : B) : MatchesReduction p f b (e b) 0 0 := by
      refine ⟨hm b v, fun _ ha ↦ ?_⟩
      rw [pow_zero, pow_one, pow_one]
      exact (hf b ha).choose_spec
    refine ⟨f, fun b _ ↦ ⟨e b, fun u ↦ (hm b u).mp, 0, 0, ht b⟩, ?_⟩
    intro a _
    obtain ⟨b, rfl⟩ := e.surjective a
    exact ⟨b, fun u ↦ (hm b u).mpr, 0, 0, (ht b).symm⟩
  rintro ⟨f, h, h'⟩
  obtain ⟨e, he, _⟩ := realization_of_pole_bounds p φ hd v f h h'
  exact ⟨e, he⟩

end Nyll.NeukirchUchida.Positive
