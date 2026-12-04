/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.ProperCechWittFrobenius
public import Mathlib.RingTheory.WittVector.Domain

/-!
# Lifting the actual Witt Čech gluing relation

An overlap relation at length `n` lifts at length `n+1` while retaining
all three original truncations. Its sole correction is in the actual
`n`-fold Verschiebung image. This is the algebraic gluing step needed for
proper cyclic character lifting; geometric torsor descent is separate.
-/

@[expose] public section

noncomputable section

namespace WittVector

variable {p : ℕ} [Fact p.Prime]
  {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- An `n`-fold Verschiebung has zero truncation through length `n`. -/
theorem truncate_iterate_verschiebung (n : ℕ) (x : WittVector p R) :
    truncate n (verschiebung^[n] x) = 0 := by
  apply TruncatedWittVector.ext
  intro i
  rw [coeff_truncate, TruncatedWittVector.coeff_zero]
  exact iterate_verschiebung_coeff_eq_zero x i.is_lt

/-- The next truncation of an `n`-fold Verschiebung only sees the original constant coefficient. -/
theorem truncate_succ_iterate_verschiebung_eq {x y : WittVector p R}
    (h : x.coeff 0 = y.coeff 0) (n : ℕ) :
    truncate (n + 1) (verschiebung^[n] x) =
      truncate (n + 1) (verschiebung^[n] y) := by
  induction n with
  | zero =>
    apply TruncatedWittVector.ext
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact truncate_verschiebung_eq_of_truncate_eq ih

/-- Coefficient maps commute with every actual iterated Verschiebung. -/
theorem map_iterate_verschiebung (f : R →+* S) (n : ℕ) (x : WittVector p R) :
    map f (verschiebung^[n] x) = verschiebung^[n] (map f x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      map_verschiebung, ih]

/-- A solved coefficient correction lifts the original finite Witt relation
one step, preserving all three given finite Witt coefficients. -/
theorem exists_truncated_relation_lift
    (f : R →+* R) (g : S →+* R) (h : T →+* R)
    (hsolve : ∀ a : R, ∃ (b : R) (s : S) (t : T), a = f b - b + g s - h t)
    (n : ℕ) (b : TruncatedWittVector p n R)
    (s : TruncatedWittVector p n S) (t : TruncatedWittVector p n T)
    (hrel : TruncatedWittVector.map f b - b + TruncatedWittVector.map g s -
      TruncatedWittVector.map h t = 0) :
    ∃ (B : WittVector p R) (S₀ : WittVector p S) (T₀ : WittVector p T),
      truncate n B = b ∧ truncate n S₀ = s ∧ truncate n T₀ = t ∧
        truncate (n + 1) (map f B - B + map g S₀ - map h T₀) = 0 := by
  obtain ⟨B₀, rfl⟩ := truncate_surjective p n R b
  obtain ⟨S₀, rfl⟩ := truncate_surjective p n S s
  obtain ⟨T₀, rfl⟩ := truncate_surjective p n T t
  let e := map f B₀ - B₀ + map g S₀ - map h T₀
  have he : truncate n e = 0 := by
    simpa only [e, map_sub, map_add, TruncatedWittVector.map_wittVector_truncate] using hrel
  have hecoeff : ∀ i < n, e.coeff i = 0 := (mem_ker_truncate n e).mp he
  have heV : e = verschiebung^[n] (e.shift n) := eq_iterate_verschiebung hecoeff
  obtain ⟨β, σ, τ, h₀⟩ := hsolve ((e.shift n).coeff 0)
  let B₁ : WittVector p R := teichmuller p β
  let S₁ : WittVector p S := teichmuller p σ
  let T₁ : WittVector p T := teichmuller p τ
  let q := map f B₁ - B₁ + map g S₁ - map h T₁
  have hq : (e.shift n).coeff 0 = q.coeff 0 := by
    change (e.shift n).coeff 0 = constantCoeff (map f B₁ - B₁ + map g S₁ - map h T₁)
    rw [map_sub, map_add, map_sub]
    exact h₀
  have hcorrection :
      map f (verschiebung^[n] B₁) - verschiebung^[n] B₁ +
          map g (verschiebung^[n] S₁) - map h (verschiebung^[n] T₁) =
        verschiebung^[n] q := by
    rw [map_iterate_verschiebung, map_iterate_verschiebung, map_iterate_verschiebung]
    clear hq h₀ heV hecoeff he hrel
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [← map_sub, ← map_add, ← map_sub, ih]
  refine ⟨B₀ - verschiebung^[n] B₁, S₀ - verschiebung^[n] S₁,
    T₀ - verschiebung^[n] T₁, ?_, ?_, ?_, ?_⟩
  · rw [map_sub, truncate_iterate_verschiebung, sub_zero]
  · rw [map_sub, truncate_iterate_verschiebung, sub_zero]
  · rw [map_sub, truncate_iterate_verschiebung, sub_zero]
  · have hexpand :
        map f (B₀ - verschiebung^[n] B₁) - (B₀ - verschiebung^[n] B₁) +
            map g (S₀ - verschiebung^[n] S₁) - map h (T₀ - verschiebung^[n] T₁) =
          e - verschiebung^[n] q := by
        rw [← hcorrection, map_sub, map_sub, map_sub]
        dsimp only [e]
        abel
    rw [hexpand, heV, map_sub,
      truncate_succ_iterate_verschiebung_eq hq n, sub_self]

end WittVector

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

open CategoryTheory

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (CommRingCat.of K))
  [IsProper c]

/-- The actual Witt overlap gluing relation on a proper two-chart cover
lifts one length, retaining the prescribed original local data. -/
theorem exists_witt_cech_relation_lift (n : ℕ)
    (b : TruncatedWittVector p n (𝒱.cover c).A01)
    (a₀ : TruncatedWittVector p n (𝒱.cover c).A0)
    (a₁ : TruncatedWittVector p n (𝒱.cover c).A1)
    (hrel : TruncatedWittVector.map
        (ArtinSchreierTheory.algebraFrobeniusHom (K := K) p) b - b +
        TruncatedWittVector.map (𝒱.cover c).ρ1.toRingHom a₁ -
          TruncatedWittVector.map (𝒱.cover c).ρ0.toRingHom a₀ = 0) :
    ∃ (B : WittVector p (𝒱.cover c).A01) (A₀ : WittVector p (𝒱.cover c).A0)
      (A₁ : WittVector p (𝒱.cover c).A1),
      WittVector.truncate n B = b ∧ WittVector.truncate n A₀ = a₀ ∧
        WittVector.truncate n A₁ = a₁ ∧
          WittVector.truncate (n + 1)
            (WittVector.map (ArtinSchreierTheory.algebraFrobeniusHom (K := K) p) B - B +
              WittVector.map (𝒱.cover c).ρ1.toRingHom A₁ -
                WittVector.map (𝒱.cover c).ρ0.toRingHom A₀) = 0 := by
  have hs (a : (𝒱.cover c).A01) : ∃ (b : (𝒱.cover c).A01)
      (a₁ : (𝒱.cover c).A1) (a₀ : (𝒱.cover c).A0),
      a = ArtinSchreierTheory.algebraFrobeniusHom (K := K) p b - b +
        (𝒱.cover c).ρ1 a₁ - (𝒱.cover c).ρ0 a₀ := by
    obtain ⟨b, a₀, a₁, ha⟩ := exists_artinSchreier_cech_decomposition p 𝒱 c a
    refine ⟨b, a₁, a₀, ?_⟩
    change a = b ^ p - b + (𝒱.cover c).ρ1 a₁ - (𝒱.cover c).ρ0 a₀
    rw [ha]
    abel
  obtain ⟨B, A₁, A₀, hB, hA₁, hA₀, hrel'⟩ := WittVector.exists_truncated_relation_lift
    (ArtinSchreierTheory.algebraFrobeniusHom (K := K) p)
    (𝒱.cover c).ρ1.toRingHom (𝒱.cover c).ρ0.toRingHom hs n b a₁ a₀ hrel
  exact ⟨B, A₀, A₁, hB, hA₀, hA₁, hrel'⟩

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
