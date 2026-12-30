/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Local.Order

/-!
# The order vector of a nonzero differential
-/

@[expose] public section
noncomputable section
open KaehlerDifferential
namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Existence of divisors for all nonzero differentials. -/
class HasCanonicalDivisor : Prop where
  /-- Realize the local orders by a finitely supported divisor. -/
  exists_divisor : ∀ ω : Ω[F⁄K], ω ≠ 0 → ∃ D : Divisor K F,
    ∀ v : Place K F, D v = v.ordDifferential ω

theorem finite_differential_support [HasCanonicalDivisor (K := K) (F := F)]
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    (Function.support fun v : Place K F => v.ordDifferential ω).Finite := by
  obtain ⟨D, hD⟩ := HasCanonicalDivisor.exists_divisor ω hω
  apply D.support.finite_toSet.subset
  intro v hv
  exact Finsupp.mem_support_iff.mpr (by rw [hD]; exact hv)

/-- Divisor of a chosen nonzero differential. -/
def canonicalDivisorOf [HasCanonicalDivisor (K := K) (F := F)]
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) : Divisor K F :=
  Finsupp.ofSupportFinite (fun v : Place K F => v.ordDifferential ω)
    (finite_differential_support hω)

theorem canonicalDivisorOf_apply [HasCanonicalDivisor (K := K) (F := F)]
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) (v : Place K F) :
    canonicalDivisorOf hω v = v.ordDifferential ω :=
  rfl

theorem canonicalDivisorOf_unique [HasCanonicalDivisor (K := K) (F := F)]
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) {D : Divisor K F}
    (h : ∀ v : Place K F, D v = v.ordDifferential ω) : D = canonicalDivisorOf hω :=
  Finsupp.ext fun v => (h v).trans (canonicalDivisorOf_apply hω v).symm

/-- Read the class and the degree expression from the same divisor. -/
def canonicalInvariants (D : Divisor K F) : Pic K F × ℕ :=
  ⟨QuotientAddGroup.mk' (Divisor.principal (K := K) (F := F)) D,
    Int.toNat (Divisor.degree D + 2) / 2⟩

open Classical in
/-- Divisor class of a canonical divisor. -/
def canonicalClass (K F : Type*) [Field K] [Field F] [Algebra K F]
    [HasCanonicalDivisor (K := K) (F := F)] : Pic K F :=
  if h : ∃ ω : Ω[F⁄K], ω ≠ 0 then
    (canonicalInvariants (canonicalDivisorOf h.choose_spec)).1
  else 0

open Classical in
/-- Numerical genus measured using degrees over the given constant field. -/
def genus (K F : Type*) [Field K] [Field F] [Algebra K F]
    [HasCanonicalDivisor (K := K) (F := F)] : ℕ :=
  if h : ∃ ω : Ω[F⁄K], ω ≠ 0 then
    (canonicalInvariants (canonicalDivisorOf h.choose_spec)).2
  else 0

end AlgebraicCurve
end
