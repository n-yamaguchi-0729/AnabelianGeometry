/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CyclicPencilValues
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilReflectionTest
import Mathlib.Tactic.LinearCombination

/-! # Transport of the cyclic relation to a pencil coordinate -/

@[expose] public section

namespace AlgebraicCurve.Divisor

open Filter AnabelianGeometry.FunctionField

variable {K F G : Type*} [Field K] [Field F] [Algebra K F] [Field G] [Algebra K G]

/-- Preservation of the cyclic relation on triples of members outside
a finite subset of the pencil. -/
def PreservesPencilCyclesAt (e : Place K F ≃ Place K G)
    (A : Divisor K F) (P Q R : Place K F) : Prop :=
  ∃ S : Set (Divisor K F), S.Finite ∧
    ∀ D ∈ completeLinearSystem A, D ∉ S → ∀ E ∈ completeLinearSystem A, E ∉ S →
      ∀ H ∈ completeLinearSystem A, H ∉ S → CyclicAt D E H P Q R →
        CyclicAt (Finsupp.domCongr e D) (Finsupp.domCongr e E) (Finsupp.domCongr e H)
          (e P) (e Q) (e R)

private theorem injective_cyclic_third {a m : K} (ha : a ≠ 0) (hm : m ≠ 0) :
    Function.Injective (fun b : K => a * m / (m - b + a)) := by
  intro b b' h
  change a * m / (m - b + a) = a * m / (m - b' + a) at h
  rw [div_eq_mul_inv, div_eq_mul_inv] at h
  exact sub_right_inj.mp (add_right_cancel (inv_injective
    (mul_left_cancel₀ (mul_ne_zero ha hm) h)))

private theorem cyclic_third_identity {a b m : K} (hb : m - b + a ≠ 0) :
    a * (m - a * m / (m - b + a)) = a * m / (m - b + a) * (m - b) := by
  linear_combination -(div_mul_cancel₀ (a * m) hb)

variable [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K G]

/-- At the observations zero, infinity and m, preservation of cyclic
products gives the functional equation on the parameter line. -/
theorem cyclic_relation_of_preservesPencilCyclesAt
    {A D : Divisor K F} {P Q R : Place K F} {x : F} {y : G} {m : K}
    (e : Place K F ≃ Place K G)
    (hpr : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
    (hp : P.HasValue x 0) (hq : Q.ord x < 0) (hr : R.HasValue x m) (hm : m ≠ 0)
    (hmin : IsMinimal (K := K) x) (ho : ∀ v, (e v).ord y = v.ord x)
    (f : K ≃ K) (hf : f 0 = 0)
    (hv : ∀ (v : Place K F) (t : K), v.HasValue x t → (e v).HasValue y (f t))
    (hd : D ∈ completeLinearSystem A) (hx : x ∈ LSpace D)
    (ht : PreservesPencilCyclesAt e A P Q R) :
    ∀ᶠ a in cofinite, ∀ᶠ b in cofinite,
      let c := a * m / (m - b + a)
      f a * (f m - f c) = f c * (f m - f b) := by
  obtain ⟨S, hs, ht⟩ := ht
  have H := (injective_pencil_member D hq).tendsto_cofinite.eventually
    hs.eventually_cofinite_notMem
  have hp' := hv P 0 hp
  rw [hf] at hp'
  filter_upwards [H, eventually_cofinite_ne (0 : K)] with a ha ha₀
  have hi := (injective_cyclic_third ha₀ hm).tendsto_cofinite
  have hj : Function.Injective (fun b : K => m - b + a) :=
    fun _ _ h => sub_right_inj.mp (add_right_cancel h)
  filter_upwards [H, hi.eventually H, hi.eventually (eventually_cofinite_ne (0 : K)),
    hi.eventually (eventually_cofinite_ne m),
    hj.tendsto_cofinite.eventually (eventually_cofinite_ne (0 : K))]
    with b hb hc hc₀ hc₁ hb₀
  let c := a * m / (m - b + a)
  have hc' : f c ≠ 0 := (f.injective.ne hc₀).trans_eq hf
  have h₀ := (cyclicAt_pencil_iff D hp hq hr a b c hc₀ (Ne.symm hc₁)).mpr
    (cyclic_third_identity hb₀)
  have h₁ := ht _ (pencil_member_of_value hd hx hq a) ha _
    (pencil_member_of_value hd hx hq b) hb _ (pencil_member_of_value hd hx hq c) hc h₀
  have hmap := map_pencil_member e hpr hq hmin ho f hv D
  rw [hmap a, hmap b, hmap c] at h₁
  exact (cyclicAt_pencil_iff _ hp' ((ho Q).trans_lt hq) (hv R m hr)
    (f a) (f b) (f c) hc' (f.injective.ne (Ne.symm hc₁))).mp h₁

end AlgebraicCurve.Divisor
