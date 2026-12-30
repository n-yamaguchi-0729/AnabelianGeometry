/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.Coherent
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.SheafEulerCharTwistPushforwardUnitSuccSubEq
public import Nyll.AlgebraicCurves.Geometry.Schemes.LocalGeometry.IsIrreducibleTopologicalKrullDimAddOneLe
public import Nyll.SchemeTheory.RingTheory.Polynomial.FwdDiffIterSuccEqZeroIffPolynomialNatDegreeLe
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # Polynomial bounds on twisted Euler characteristics

Work with the subgroup of integer sequences represented by polynomials
below a fixed degree. Dévissage then applies to any downward-closed
condition on the support which supplies a bound on the first difference.
-/

@[expose] public noncomputable section

open Polynomial CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.OModulePresheaf

namespace EulerBounds

/-- Integer sequences represented by rational polynomials of degree below the bound. -/
def sequences (d : ℕ) : AddSubgroup (ℕ → ℤ) where
  carrier := {f | ∃ p : ℚ[X], p.degree < d ∧ ∀ n : ℕ, (f n : ℚ) = p.eval (n : ℚ)}
  zero_mem' := ⟨0, degree_zero.trans_lt (WithBot.bot_lt_coe _),
    fun _ => by rw [Pi.zero_apply, Int.cast_zero, eval_zero]⟩
  add_mem' := by
    rintro f g ⟨p, hp, a⟩ ⟨q, hq, b⟩
    refine ⟨p + q, (degree_add_le _ _).trans_lt (max_lt hp hq), fun n => ?_⟩
    rw [Pi.add_apply, Int.cast_add, a, b, eval_add]
  neg_mem' := by
    rintro f ⟨p, hp, a⟩
    refine ⟨-p, (degree_neg p).trans_lt hp, fun n => ?_⟩
    rw [Pi.neg_apply, Int.cast_neg, a, eval_neg]

theorem shift {d : ℕ} {f : ℕ → ℤ} (hf : f ∈ sequences d) :
    (fun n => f (n + 1)) ∈ sequences d := by
  obtain ⟨p, hp, eval⟩ := hf
  have one : (X + C 1 : ℚ[X]).degree = 1 := degree_X_add_C _
  refine ⟨p.comp (X + C 1), ?_, fun n => ?_⟩
  · rw [degree_comp (zero_lt_one.trans_eq one.symm), one, mul_one]
    exact hp
  · rw [eval, eval_comp, eval_add, eval_X, eval_C, Nat.cast_add, Nat.cast_one]

theorem primitive {d : ℕ} (f : ℕ → ℤ)
    (h : (fun n => f (n + 1) - f n) ∈ sequences d) : f ∈ sequences (d + 1) := by
  obtain ⟨q, hq, he⟩ := h
  exact Polynomial.exists_degree_lt_of_forall_nat_sub_eq (fun n => (f n : ℚ)) q d hq
    (fun n => (Int.cast_sub _ _).symm.trans (he n))

variable {k : Type u} [Field k] {V : Scheme.{u}} {π : V ⟶ Spec (.of k)}

/-- Euler characteristics of successive tensor twists. -/
def values (K : V.OrderedAffineCover) (L : V.Modules) (G : OModulePresheaf π) (n : ℕ) : ℤ :=
  (G.twist (L.tensorPow n)).eulerChar K

theorem devissage (π : V ⟶ Spec (.of k)) [IsProper π] (K : V.OrderedAffineCover)
    (L : V.Modules) (hL : Scheme.Modules.IsInvertible L)
    (A : Closeds V → ℕ → Prop)
    (down : ∀ {Y Z : Closeds V} {d}, Y ≤ Z → A Z d → A Y d)
    (step : ∀ (Z : Closeds V), (Z : Set V).Nonempty →
      IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme →
      (∀ Y < Z, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent →
        G.SupportedIn Y → ∀ d, A Y d → values K L G ∈ sequences d) →
      ∀ d, A Z d → values K L
        (pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) ∈ sequences d) :
    ∀ Y (G : OModulePresheaf π), G.IsCoherent → G.IsQuasicoherent →
      G.SupportedIn Y → ∀ d, A Y d → values K L G ∈ sequences d := by
  refine forall_coherent_of_forall_integral π
    (fun Y G => ∀ d, A Y d → values K L G ∈ sequences d) ?_
    (fun _ _ _ le h d a => h d (down le a)) ?_ step
  · intro Y G h d _
    have hz : values K L G = 0 := by
      funext n
      refine eulerChar_eq_zero_of_subsingleton _ K fun U => ?_
      have := h U
      exact inferInstanceAs (Subsingleton (G.obj U.val ⊗[Γ(V, U.val)] Γ(L.tensorPow n, U.val)))
    rw [hz]
    exact (sequences d).zero_mem
  · rintro Y F G H ⟨S⟩ fc fq gc gq hc hq
    have eq : values K L G = values K L F + values K L H :=
      funext (eulerChar_twist_add π K L hL.exists_trivialization S fc fq gc gq hc hq)
    refine ⟨fun f h d a => ?_, fun f g d a => ?_, fun g h d a => ?_⟩
    · rw [eq]
      exact (sequences d).add_mem (f d a) (h d a)
    · have b := (sequences d).sub_mem (g d a) (f d a)
      rwa [eq, add_sub_cancel_left] at b
    · have b := (sequences d).sub_mem (g d a) (h d a)
      rwa [eq, add_sub_cancel_right] at b

theorem dimension (π : V ⟶ Spec (.of k)) [IsProper π] (K : V.OrderedAffineCover)
    (L : V.Modules) (hL : Scheme.Modules.IsInvertible L) :
    ∀ Y (G : OModulePresheaf π), G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y →
      ∀ d : ℕ, topologicalKrullDim Y < d → values K L G ∈ sequences d := by
  refine devissage π K L hL (fun Y d => topologicalKrullDim Y < d) ?_ ?_
  · intro Y Z d h hd
    exact (Topology.IsInducing.topologicalKrullDim_le
      (Topology.IsEmbedding.inclusion (show (Y : Set V) ⊆ Z from h)).isInducing).trans_lt hd
  · intro Z ne integral ih d hd
    have irr : IsIrreducible (Z : Set V) := by
      let i := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
      have r : Set.range i = (Z : Set V) :=
        (Scheme.IdealSheafData.range_subschemeι _).trans
          (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
      rw [← r, ← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image i i.continuous.continuousOn
    cases d with
    | zero =>
      have : IrreducibleSpace Z := Subtype.irreducibleSpace irr
      have : Nonempty (IrreducibleCloseds Z) :=
        ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
      have low : 0 ≤ topologicalKrullDim Z := Order.krullDim_nonneg
      exact False.elim ((not_lt_of_ge low) (by simpa only [Nat.cast_zero] using hd))
    | succ e =>
      have drop (W : Closeds V) (lt : W < Z) : topologicalKrullDim W < e := by
        have h := irr.topologicalKrullDim_add_one_le_of_isClosed_of_ne W.isClosed lt.le
          (fun eq => lt.ne (Closeds.ext eq))
        rw [Nat.cast_succ] at hd
        exact ENat.WithBot.add_one_le_natCast_iff.mp
          (h.trans (ENat.WithBot.lt_add_one_iff.mp hd))
      obtain ⟨U, W, F, H, u, w, fc, fq, fs, hc, hq, hs, diff⟩ :=
        exists_eulerChar_twist_pushforwardUnit_succ_sub_eq π K L hL.exists_trivialization Z ne
          integral
      apply primitive
      refine (congrArg (fun f => f ∈ sequences e) (funext diff)).mpr ?_
      exact (sequences e).sub_mem (shift (ih U u F fc fq fs e (drop U u)))
        (ih W w H hc hq hs e (drop W w))

end EulerBounds

theorem exists_polynomial_forall_eulerChar_twist_tensorPow_eq
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
    (K : V.OrderedAffineCover) (G : OModulePresheaf π)
    (hc : G.IsCoherent) (hq : G.IsQuasicoherent)
    (Y : TopologicalSpace.Closeds V) (hY : G.SupportedIn Y)
    (d : ℕ) (hd : topologicalKrullDim Y ≤ d)
    (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
        :
    ∃ p : Polynomial ℚ, p.natDegree ≤ d ∧
      ∀ n : ℕ, ((G.twist (L.tensorPow n)).eulerChar K : ℚ) = p.eval (n : ℚ) := by
  have bound : topologicalKrullDim Y < (↑(d + 1) : WithBot ℕ∞) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact ENat.WithBot.lt_add_one_iff.mpr hd
  obtain ⟨p, deg, ev⟩ := EulerBounds.dimension π K L ⟨hL⟩ Y G hc hq hY (d + 1) bound
  refine ⟨p, ?_, ev⟩
  by_cases zero : p = 0
  · rw [zero, natDegree_zero]
    exact Nat.zero_le _
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt zero).mpr deg)

end AlgebraicGeometry.OModulePresheaf
