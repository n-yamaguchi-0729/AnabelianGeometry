/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilOppositeValues
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilValueOrders

/-!
# From a cofinite opposite-ratio test to the reflection identity

The exceptional set of pencil members is allowed to depend on the two
places. The first place gives the point at infinity in this chart.
-/

@[expose] public section

namespace AlgebraicCurve.Divisor

open Filter AnabelianGeometry.FunctionField

variable {K F G : Type*} [Field K] [Field F] [Algebra K F] [Field G] [Algebra K G]

/-- Preservation of opposite ratios for pairs of pencil members outside
a finite subset, at one fixed pair of observation points. -/
def PreservesPencilOppositesAt (e : Place K F ≃ Place K G)
    (A : Divisor K F) (P Q : Place K F) : Prop :=
  ∃ S : Set (Divisor K F), S.Finite ∧
    ∀ D ∈ completeLinearSystem A, D ∉ S → ∀ E ∈ completeLinearSystem A, E ∉ S →
      OppositeAt D E P Q → OppositeAt (Finsupp.domCongr e D) (Finsupp.domCongr e E) (e P) (e Q)

variable [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K G]
  {A D : Divisor K F} {P : Place K F} {x : F} {y : G}
  (e : Place K F ≃ Place K G)
  (hpr : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
  (hp : P.ord x < 0) (hm : IsMinimal (K := K) x) (ho : ∀ v, (e v).ord y = v.ord x)
  (f : K → K)
  (hv : ∀ (v : Place K F) (t : K), v.HasValue x t → (e v).HasValue y (f t))

include hp hm ho hpr hv

/-- The image of each finite pencil member has the full corresponding zero divisor. -/
theorem map_pencil_member (D : Divisor K F) (t : K) :
    Finsupp.domCongr e (divOf (x - algebraMap K F t) + D) =
      divOf (y - algebraMap K G (f t)) + Finsupp.domCongr e D := by
  rw [map_add]
  refine congrArg (· + Finsupp.domCongr e D) ?_
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  change divOf (x - algebraMap K F t) (e.symm (e v)) = _
  rw [e.symm_apply_apply, divOf_coeff, divOf_coeff, ord_sub_value_of_minimal e hpr hp hm ho f hv]

/-- An opposite-ratio test at generic second points gives the reflection
identity for cofinitely many centers, each with its own finite exceptions. -/
theorem reflections_of_preservesPencilOppositesAt
    (hi : Function.Injective f) (hd : D ∈ completeLinearSystem A)
    (hx : x ∈ LSpace D) (ht : ∀ᶠ Q in cofinite, PreservesPencilOppositesAt e A P Q) :
    ∀ᶠ m in cofinite, ∀ᶠ t in cofinite, f t + f (2 * m - t) = 2 * f m := by
  choose v hval using Place.exists_hasValue_of_pole hp
  have hinj : Function.Injective v := by
    intro a b hab
    exact (hval a).unique (hab.symm ▸ hval b)
  filter_upwards [hinj.tendsto_cofinite.eventually ht] with m h
  obtain ⟨S, hs, ht⟩ := h
  let r (t : K) := 2 * m - t
  have hr : Function.Injective r := fun _ _ h => sub_right_inj.mp h
  have H := (injective_pencil_member D hp).tendsto_cofinite.eventually
    hs.eventually_cofinite_notMem
  filter_upwards [H, hr.tendsto_cofinite.eventually H,
    hr.tendsto_cofinite.eventually (eventually_cofinite_ne m)] with t hu hw hne
  have hne' : m ≠ r t := Ne.symm hne
  have h₀ := (oppositeAt_pencil_iff D hp (hval m) t (r t) hne').mpr
    (add_sub_cancel _ _)
  have h₁ := ht _ (pencil_member_of_value hd hx hp t) hu _
    (pencil_member_of_value hd hx hp (r t)) hw h₀
  rw [map_pencil_member e hpr hp hm ho f hv, map_pencil_member e hpr hp hm ho f hv] at h₁
  exact (oppositeAt_pencil_iff _ ((ho P).trans_lt hp) (hv _ m (hval m))
    (f t) (f (r t)) (hi.ne hne')).mp h₁

end AlgebraicCurve.Divisor
