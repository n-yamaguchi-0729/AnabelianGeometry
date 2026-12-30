/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilDeckOrbit
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilDivisorTransport

/-!
# Transport of the deck involution

Fiber equivalence of two complete double pencils determines the
nontrivial deck action, including the branch points.
-/

public section

namespace AlgebraicCurve.Place

open Divisor

variable {K F G : Type*} [Field K] [Field F] [Field G] [Algebra K F] [Algebra K G]
  {x : F} {y : G} {v w : Place K F}

theorem samePencilFiber_iff_of_value {a : K} (hv : v.HasValue x a) :
    SamePencilFiber x v w ↔ w.HasValue x a := by
  constructor
  · rintro (⟨t, ht, ht'⟩ | h)
    · exact ht.unique hv ▸ ht'
    · exact (not_lt_of_ge (v.ord_nonneg_of_mem hv.mem) h.1).elim
  · exact fun h => Or.inl ⟨_, hv, h⟩

theorem samePencilFiber_iff_of_pole (hv : v.ord x < 0) :
    SamePencilFiber x v w ↔ w.ord x < 0 := by
  constructor
  · rintro (⟨t, ht, _⟩ | h)
    · exact (not_lt_of_ge (v.ord_nonneg_of_mem ht.mem) hv).elim
    · exact h.2
  · exact fun h => Or.inr ⟨hv, h⟩

variable {e : Place K F ≃ Place K G}

/-- Transport of fibers through a place correspondence also transports
the deck action, without an unramifiedness restriction on the places. -/
theorem deck_smul_eq_of_samePencilFiber (σ : F ≃ₐ[K] F) (τ : G ≃ₐ[K] G)
    (hσ : ∀ v w : Place K F, SamePencilFiber x v w ↔ v = w ∨ σ • v = w)
    (hτ : ∀ v w : Place K G, SamePencilFiber y v w ↔ v = w ∨ τ • v = w)
    (h : ∀ v w, SamePencilFiber y (e v) (e w) ↔ SamePencilFiber x v w)
    (v : Place K F) : e (σ • v) = τ • e v := by
  have hu := (hτ _ _).mp ((h _ _).mpr ((hσ v (σ • v)).mpr (Or.inr rfl)))
  rcases hu with hfix | he
  · obtain ⟨w, hw⟩ := e.surjective (τ • e v)
    have hz := (hσ _ _).mp ((h v w).mp ((hτ _ _).mpr (Or.inr hw.symm)))
    rcases hz with h₁ | h₂
    · exact hfix.symm.trans ((congrArg e h₁).trans hw)
    · exact (congrArg e h₂).trans hw
  · exact he.symm

variable [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K G]

/-- A correspondence preserving principal divisors and identifying the
two pole divisors identifies the fibers of the complete pencils. -/
theorem samePencilFiber_iff_of_complete
    (hpr : ∀ A : Divisor K F, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal)
    {D : Divisor K F} (hD : 0 ≤ D)
    (hℓ : ∀ w, ell (Finsupp.domCongr e D - Finsupp.single w 1) = 1)
    (hx : x ∈ LSpace D) (hy : y ∈ LSpace (Finsupp.domCongr e D))
    (hx' : Transcendental K x) (hy' : Transcendental K y)
    (ho : ∀ u : Place K F, (e u).ord y = u.ord x) (v w : Place K F) :
    SamePencilFiber y (e v) (e w) ↔ SamePencilFiber x v w := by
  by_cases hv : v.ord x < 0
  · rw [samePencilFiber_iff_of_pole hv, samePencilFiber_iff_of_pole ((ho v).trans_lt hv), ho]
  obtain ⟨a, ha, _⟩ := v.exists_hasValue_of_surjective
    (v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v))
    (v.mem_toValuationSubring_of_ord_nonneg (le_of_not_gt hv))
  obtain ⟨b, hb, _⟩ := (e v).exists_hasValue_of_surjective
    ((e v).isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed _))
    ((e v).mem_toValuationSubring_of_ord_nonneg ((ho v).symm ▸ le_of_not_gt hv))
  have ha' : x ≠ algebraMap K F a := fun he => hx' (he.symm ▸ isAlgebraic_algebraMap a)
  have hb' : y ≠ algebraMap K G b := fun he => hy' (he.symm ▸ isAlgebraic_algebraMap b)
  rw [samePencilFiber_iff_of_value ha, samePencilFiber_iff_of_value hb,
    hasValue_iff_vanishesAt_sub, hasValue_iff_vanishesAt_sub, vanishesAt_iff, vanishesAt_iff,
    or_iff_right (sub_ne_zero.mpr ha'), or_iff_right (sub_ne_zero.mpr hb'),
    ord_sub_value_of_complete_pencil e hpr hD hℓ hx hy ha' hb' ha hb w]

end AlgebraicCurve.Place
