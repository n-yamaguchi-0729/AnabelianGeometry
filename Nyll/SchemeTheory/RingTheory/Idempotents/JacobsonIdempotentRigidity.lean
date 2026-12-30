/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Prod
import Nyll.SchemeTheory.RingTheory.QuotientBaseChange
import StacksFrontier.RingTheory.Idempotents.Lifting

/-!
# Rigidity and descent of idempotents

Reduction modulo an ideal in the Jacobson radical is injective on idempotents
by Stacks Tag 09XF.

An idempotent modulo an extended maximal ideal can also be lifted modulo a
principal ideal whose radical contains that extension.
-/

@[expose] public section

universe u

namespace IsIdempotentElem

/-- Two idempotents with the same image modulo an ideal in the Jacobson
radical are equal. -/
theorem eq_of_quotient_eq_of_le_jacobson
    {R : Type u} [CommRing R] (J : Ideal R) (hJ : J ≤ Ideal.jacobson ⊥)
    {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hquot : Ideal.Quotient.mk J e = Ideal.Quotient.mk J f) : e = f := by
  have himage : _root_.idemMap J ⟨e, he⟩ = _root_.idemMap J ⟨f, hf⟩ := Subtype.ext hquot
  exact congrArg Subtype.val (_root_.idemMap_injective J hJ himage)

end IsIdempotentElem

namespace IsLocalRing

private theorem isNilpotent_quotient_of_mem_extended_maximalIdeal
    {R P : Type*} [CommRing R] [IsLocalRing R] [CommRing P] [Algebra R P]
    {b : R} (hnil : ∀ c ∈ maximalIdeal R, ∃ n : ℕ, b ∣ c ^ n)
    {x : P} (hx : x ∈ (maximalIdeal R).map (algebraMap R P)) :
    IsNilpotent (Ideal.Quotient.mk (Ideal.span {algebraMap R P b}) x) := by
  have hbase : maximalIdeal R ≤ (Ideal.span {b}).radical := fun c hc ↦
    Ideal.mem_radical_iff.mpr ((hnil c hc).imp fun _ h ↦ Ideal.mem_span_singleton.mpr h)
  have hmap := (Ideal.map_mono (f := algebraMap R P) hbase).trans
    (Ideal.map_radical_le (algebraMap R P))
  rw [Ideal.map_span, Set.image_singleton] at hmap
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (hmap hx)
  refine ⟨n, ?_⟩
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hn

private theorem exists_idempotent_lift_mod_principal
    {R P : Type*} [CommRing R] [IsLocalRing R] [CommRing P] [Algebra R P]
    {b : R} (hb : b ∈ maximalIdeal R)
    (hnil : ∀ c ∈ maximalIdeal R, ∃ n : ℕ, b ∣ c ^ n)
    (e : P) (he : e * e - e ∈ (maximalIdeal R).map (algebraMap R P)) :
    ∃ x : P, x * x - x ∈ Ideal.span {algebraMap R P b} ∧
      x - e ∈ (maximalIdeal R).map (algebraMap R P) := by
  let B := Ideal.span {algebraMap R P b}
  let L := (maximalIdeal R).map (algebraMap R P)
  let q := Ideal.Quotient.mk B
  let f := Ideal.Quotient.mk (L.map q)
  have hBL : B ≤ L :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hb)
  have hker (z : P ⧸ B) (hz : z ∈ RingHom.ker f) : IsNilpotent z := by
    change z ∈ RingHom.ker (Ideal.Quotient.mk (L.map q)) at hz
    rw [Ideal.mk_ker] at hz
    obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hz
    exact isNilpotent_quotient_of_mem_extended_maximalIdeal hnil hr
  have he' : IsIdempotentElem (f (q e)) := by
    rw [IsIdempotentElem, ← sub_eq_zero, ← map_mul f, ← map_sub f, ← map_mul q, ← map_sub q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem q he)
  obtain ⟨z, hz, hez⟩ :=
    exists_isIdempotentElem_eq_of_ker_isNilpotent f hker _ ⟨q e, rfl⟩ he'
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨x, ?_, ?_⟩
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (x * x - x) = 0
    rw [map_sub, map_mul, hz.eq, sub_self]
  · have hxe : q (x - e) ∈ L.map q := by
      rw [map_sub]
      exact (Ideal.Quotient.eq (I := L.map q)).mp hez
    obtain ⟨c, hc, hqc⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hxe
    have hd : x - e - c ∈ B := (Ideal.Quotient.eq (I := B)).mp hqc.symm
    exact sub_add_cancel (x - e) c ▸ Ideal.add_mem L (hBL hd) hc

private theorem sub_mem_principal_of_idempotent_lifts
    {R P : Type*} [CommRing R] [IsLocalRing R] [CommRing P] [Algebra R P]
    {b : R} (hnil : ∀ c ∈ maximalIdeal R, ∃ n : ℕ, b ∣ c ^ n)
    {x y : P} (hx : x * x - x ∈ Ideal.span {algebraMap R P b})
    (hy : y * y - y ∈ Ideal.span {algebraMap R P b})
    (hxy : x - y ∈ (maximalIdeal R).map (algebraMap R P)) :
    x - y ∈ Ideal.span {algebraMap R P b} := by
  let q := Ideal.Quotient.mk (Ideal.span {algebraMap R P b})
  have hide (z : P) (hz : z * z - z ∈ Ideal.span {algebraMap R P b}) :
      IsIdempotentElem (q z) := by
    rw [IsIdempotentElem, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
  have hn : IsNilpotent (q x - q y) := by
    rw [← map_sub]
    exact isNilpotent_quotient_of_mem_extended_maximalIdeal hnil hxy
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (x - y) = 0
  rw [map_sub, sub_eq_zero]
  exact eq_of_isNilpotent_sub_of_isIdempotentElem (hide x hx) (hide y hy) hn

private theorem map_sq_sub_mem_principal
    {R P Q : Type*} [CommRing R] [CommRing P] [CommRing Q]
    [Algebra R P] [Algebra R Q] (f : P →ₐ[R] Q) {b : R} {x : P}
    (hx : x * x - x ∈ Ideal.span {algebraMap R P b}) :
    f x * f x - f x ∈ Ideal.span {algebraMap R Q b} := by
  have h := Ideal.mem_map_of_mem f.toRingHom hx
  rw [Ideal.map_span, Set.image_singleton] at h
  change f (x * x - x) ∈ Ideal.span {f (algebraMap R P b)} at h
  rwa [map_sub, map_mul, AlgHom.commutes] at h

private theorem smul_mem_extended_maximalIdeal
    {R P : Type*} [CommRing R] [IsLocalRing R] [CommRing P] [Algebra R P]
    {π : R} (hπ : π ∈ maximalIdeal R) (x : P) :
    π • x ∈ (maximalIdeal R).map (algebraMap R P) := by
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hπ)

/-- Idempotents in two algebras over a local ring that agree after reduction descend
to the common base under the stated overlap conditions. -/
theorem exists_sub_algebraMap_mem_map_maximalIdeal_of_mul_self_sub_mem_of_smul_eq_add
    {R : Type*} [CommRing R] [IsLocalRing R]
    {P P' P'' : Type*} [CommRing P] [CommRing P'] [CommRing P'']
    [Algebra R P] [Algebra R P'] [Algebra R P'']
    (u : P →ₐ[R] P'') (u' : P' →ₐ[R] P'')
    (h0 : ∀ (x : P) (x' : P'), u x = u' x' →
      ∃ r : R, x = algebraMap R P r ∧ x' = algebraMap R P' r)
    (a π : R) (hπ : π ∈ maximalIdeal R)
    (hnil : ∀ c ∈ maximalIdeal R, ∃ n : ℕ, a * π ∣ c ^ n)
    (htor : ∀ y : P'', (∃ (p : P) (p' : P'), (a * π) • y = u p + u' p') →
      ∃ (p : P) (p' : P'), a • y = u p + u' p')
    (e : P) (e' : P')
    (he : e * e - e ∈ (maximalIdeal R).map (algebraMap R P))
    (he' : e' * e' - e' ∈ (maximalIdeal R).map (algebraMap R P'))
    (hu : u e - u' e' ∈ (maximalIdeal R).map (algebraMap R P'')) :
    ∃ r : R, e - algebraMap R P r ∈ (maximalIdeal R).map (algebraMap R P) ∧
      e' - algebraMap R P' r ∈ (maximalIdeal R).map (algebraMap R P') := by
  have hb : a * π ∈ maximalIdeal R := Ideal.mul_mem_left _ a hπ
  obtain ⟨x, hx, hxe⟩ := exists_idempotent_lift_mod_principal hb hnil e he
  obtain ⟨x', hx', hxe'⟩ := exists_idempotent_lift_mod_principal hb hnil e' he'
  let J := (maximalIdeal R).map (algebraMap R P'')
  let qJ := Ideal.Quotient.mk J
  have hJx : qJ (u x) = qJ (u e) := by
    apply (Ideal.Quotient.eq (I := J)).mpr
    have h := Ideal.mem_map_of_mem u.toRingHom hxe
    rw [u.map_extendedIdeal] at h
    change u (x - e) ∈ J at h
    rwa [map_sub] at h
  have hJx' : qJ (u' x') = qJ (u' e') := by
    apply (Ideal.Quotient.eq (I := J)).mpr
    have h := Ideal.mem_map_of_mem u'.toRingHom hxe'
    rw [u'.map_extendedIdeal] at h
    change u' (x' - e') ∈ J at h
    rwa [map_sub] at h
  have hdiff : u x - u' x' ∈ J :=
    (Ideal.Quotient.eq (I := J)).mp (hJx.trans (((Ideal.Quotient.eq
      (I := J)).mpr hu).trans hJx'.symm))
  have hspan := sub_mem_principal_of_idempotent_lifts hnil
    (map_sq_sub_mem_principal u hx) (map_sq_sub_mem_principal u' hx') hdiff
  obtain ⟨y, hy⟩ := (Ideal.mem_span_singleton.mp hspan)
  have hδ : u x - u' x' = (a * π) • y := by
    rw [Algebra.smul_def]
    exact hy
  obtain ⟨p, p', hp⟩ := htor y ⟨x, -x', by rw [← hδ, map_neg, sub_eq_add_neg]⟩
  let d : P × P' →ₗ[R] P'' := u.toLinearMap.coprod (-u'.toLinearMap)
  have hd (z : P × P') : d z = u z.1 - u' z.2 := by
    rw [sub_eq_add_neg]
    rfl
  let z : P × P' := (x, x') - π • (p, -p')
  have hz : d z = 0 := by
    change d ((x, x') - π • (p, -p')) = 0
    have dx : d (x, x') = u x - u' x' := hd _
    have dp : d (p, -p') = u p + u' p' := by
      rw [hd]
      change u p - u' (-p') = _
      rw [map_neg, sub_neg_eq_add]
    rw [map_sub, map_smul, dx, dp, hδ, ← hp, smul_smul, mul_comm π a, sub_self]
  obtain ⟨r, hr, hr'⟩ := h0 z.1 z.2 (sub_eq_zero.mp ((hd z).symm.trans hz))
  refine ⟨r, ?_, ?_⟩
  · let I := (maximalIdeal R).map (algebraMap R P)
    let q := Ideal.Quotient.mk I
    have hπp : q (π • p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (smul_mem_extended_maximalIdeal hπ p)
    apply (Ideal.Quotient.eq (I := I)).mp
    calc
      q e = q x := ((Ideal.Quotient.eq (I := I)).mpr hxe).symm
      _ = q z.1 := by
        change q x = q (x - π • p)
        rw [map_sub, hπp, sub_zero]
      _ = q (algebraMap R P r) := congrArg q hr
  · let I := (maximalIdeal R).map (algebraMap R P')
    let q := Ideal.Quotient.mk I
    have hπp : q (π • (-p')) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (smul_mem_extended_maximalIdeal hπ (-p'))
    apply (Ideal.Quotient.eq (I := I)).mp
    calc
      q e' = q x' := ((Ideal.Quotient.eq (I := I)).mpr hxe').symm
      _ = q z.2 := by
        change q x' = q (x' - π • (-p'))
        rw [map_sub, hπp, sub_zero]
      _ = q (algebraMap R P' r) := congrArg q hr'

end IsLocalRing
