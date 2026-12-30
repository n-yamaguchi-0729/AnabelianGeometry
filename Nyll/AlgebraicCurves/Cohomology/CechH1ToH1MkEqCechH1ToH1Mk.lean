/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections

/-! # Representatives of adelic classes by chartwise approximation -/

public section

namespace AlgebraicCurve

section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  {S T : Set (Place K F)} {D : Divisor K F}

/-- A rational approximation on a collection of places, with prescribed error divisor. -/
@[expose]
def Approximates (D : Divisor K F) (α : repartitions K F) (S : Set (Place K F)) (a : F) : Prop :=
  ∀ v ∈ S, v.adicValuation (α.val v - a) ≤ WithZero.exp (D v)

/-- Two approximations of the same repartition differ by an overlap section. -/
theorem Approximates.difference {α : repartitions K F} {a b : F}
    (ha : Approximates D α S a) (hb : Approximates D α T b) : b - a ∈ lSpaceOn (S ∩ T) D := by
  rintro v ⟨i,j⟩
  have h := (v.adicValuation.map_sub _ _).trans (max_le (ha v i) (hb v j))
  rwa [sub_sub_sub_cancel_left] at h

theorem cechClass_iff (cover : S ∪ T = Set.univ) (α : repartitions K F)
    (f : lSpaceOn (S ∩ T) D) :
    cechH1ToH1 cover D (Submodule.Quotient.mk f) = Submodule.Quotient.mk α ↔
      ∃ a b : F, Approximates D α S a ∧ Approximates D α T b ∧ b - a = f.val := by
  rw [eq_comm, cechH1ToH1_mk, Submodule.Quotient.eq, Submodule.mem_sup]
  constructor
  · rintro ⟨r, hr, t, ht, eq⟩
    obtain ⟨a, const⟩ := mem_principalRepartitions_iff.mp ht
    have bound (v : Place K F) :
        v.adicValuation (α.val v - (extendOffChart K S f.val).val v - a) ≤ WithZero.exp (D v) := by
      have val := congrArg (fun z : repartitions K F => z.val v) eq
      change r.val v + t.val v = α.val v - (extendOffChart K S f.val).val v at val
      rw [const] at val
      rw [← val, add_sub_cancel_right]
      exact hr v
    have left : Approximates D α S a := by
      intro v i
      simpa only [coe_extendOffChart_apply_of_mem _ i, sub_zero] using bound v
    refine ⟨a, f.val + a, left, ?_, add_sub_cancel_right _ _⟩
    intro v j
    rw [← sub_sub]
    by_cases i : v ∈ S
    · rw [sub_right_comm]
      exact (v.adicValuation.map_sub _ _).trans (max_le (left v i) (f.property v ⟨i,j⟩))
    · simpa only [coe_extendOffChart_apply_of_not_mem _ i] using bound v
  · rintro ⟨a, b, ha, hb, e⟩
    let t := algebraMap F (repartitions K F) a
    refine ⟨α - extendOffChart K S f.val - t, ?_, t, algebraMap_mem_principalRepartitions a,
      sub_add_cancel _ _⟩
    intro v
    change v.adicValuation (α.val v - (extendOffChart K S f.val).val v - a) ≤ _
    by_cases i : v ∈ S
    · rw [coe_extendOffChart_apply_of_mem _ i, sub_zero]
      exact ha v i
    · have both : v ∈ S ∪ T := cover ▸ Set.mem_univ v
      rw [coe_extendOffChart_apply_of_not_mem _ i, sub_sub, ← e, sub_add_cancel]
      exact hb v (both.resolve_left i)

end

theorem cechH1ToH1_mk_eq_cechH1ToH1_mk_of_crossSections
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    {S₀ S₁ T₀ T₁ : Set (Place K F)} (hS : S₀ ∪ S₁ = Set.univ) (hT : T₀ ∪ T₁ = Set.univ)
    (f : ↥(lSpaceOn (S₀ ∩ S₁) (0 : Divisor K F))) (f' : ↥(lSpaceOn (T₀ ∩ T₁) (0 : Divisor K F)))
    (g₀₀ g₀₁ g₁₀ g₁₁ : F)
    (h₀₀ : g₀₀ ∈ lSpaceOn (S₀ ∩ T₀) (0 : Divisor K F)) (h₀₁ : g₀₁ ∈ lSpaceOn (S₀ ∩ T₁) (0 :
      Divisor K F))
    (h₁₀ : g₁₀ ∈ lSpaceOn (S₁ ∩ T₀) (0 : Divisor K F)) (h₁₁ : g₁₁ ∈ lSpaceOn (S₁ ∩ T₁) (0 :
      Divisor K F))
    (e₀ : g₀₀ = g₁₀ + (f : F)) (e₁ : g₀₁ = g₁₁ + (f : F)) (e₀' : g₀₁ = g₀₀ + (f' : F)) :
    cechH1ToH1 hS 0 (Submodule.Quotient.mk f) = cechH1ToH1 hT 0 (Submodule.Quotient.mk f') := by
  rw [cechH1ToH1_mk hT, cechClass_iff hS]
  have row (U : Set (Place K F)) (x y : F) (a : x ∈ lSpaceOn (U ∩ T₀) (0 : Divisor K F))
      (b : y ∈ lSpaceOn (U ∩ T₁) (0 : Divisor K F)) (e : y = x + f'.val) :
      Approximates 0 (extendOffChart K T₀ f'.val) U (-x) := by
    intro v i
    rw [sub_neg_eq_add]
    by_cases j : v ∈ T₀
    · rw [coe_extendOffChart_apply_of_mem _ j, zero_add]
      exact a v ⟨i,j⟩
    · have both : v ∈ T₀ ∪ T₁ := hT ▸ Set.mem_univ v
      rw [coe_extendOffChart_apply_of_not_mem _ j, add_comm, ← e]
      exact b v ⟨i,both.resolve_left j⟩
  refine ⟨-g₀₀, -g₁₀, row S₀ _ _ h₀₀ h₀₁ e₀', row S₁ _ _ h₁₀ h₁₁ ?_, ?_⟩
  · have e : g₁₁ + f.val = (g₁₀ + f'.val) + f.val := by
      rw [← e₁, e₀', e₀, add_right_comm]
    exact add_right_cancel e
  · rw [neg_sub_neg, e₀, add_sub_cancel_left]

end AlgebraicCurve
