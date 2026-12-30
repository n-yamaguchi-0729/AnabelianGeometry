/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.EquivalenceTower
public import Nyll.NeukirchUchida.Positive.Rank.DivisorBase

/-! # Tower maps on divisors and full-rank valuations of ground fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal (ValueIndependent)

private theorem restrict_in_tower {F G M : Type*} [Field F] [Field G] [Field M]
    [Algebra F G] [Algebra F M] [Algebra G M] [IsScalarTower F G M]
    (U : ValuationSubring M) :
    (U.comap (algebraMap G M)).comap (algebraMap F G) = U.comap (algebraMap F M) := by
  apply SetLike.ext
  intro x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ValuationSubring.mem_comap,
    IsScalarTower.algebraMap_apply F G M]

variable {K L D C A B : Type*} [Field K] [Field L] [Field D] [Field C] [Field A] [Field B]
    [Algebra K D] [Algebra L C] [Algebra K A] [Algebra L B] [Algebra D A] [Algebra C B]
    [IsScalarTower K D A] [IsScalarTower L C B] [IsAlgClosure K A] [IsAlgClosure L B]
    [IsAlgClosure D A] [IsAlgClosure C B] [Infinite K] [Infinite L] [Infinite D] [Infinite C]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra k D] [Algebra l C] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    [Algebra.EssFiniteType k D] [Algebra.EssFiniteType l C]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ψ : Gal(A/D) ≃ₜ* Gal(B/C)) {d : ℕ}
    (hψ : ∀ g, (ψ g).restrictScalars L = φ (g.restrictScalars K))

local notation "Flags" F:max E:max => {U : ValuationSubring E // ValueRankAtLeast F d U}
local notation "Divs" r:max F:max E:max =>
  {U : ValuationSubring E // IsDivisorial r (U.comap (algebraMap F E))}
local notation "Full" F:max => {T : ValuationSubring F // ∃ x : Fin d → Fˣ, ValueIndependent T x}
local notation "Base" r:max F:max => {V : ValuationSubring F // IsDivisorial r V}

include hψ in
/-- Full-rank valuations of the ground fields are matched compatibly
with the restriction maps of corresponding extensions. -/
theorem fullBaseEquiv_tower (hd : Algebra.trdeg k K = d) (he : Algebra.trdeg k D = d)
    (s : Full K) (t : Full D) (ht : t.val.comap (algebraMap K D) = s.val) :
    (fullBaseEquiv k l ψ he t).val.comap (algebraMap L C) =
      (fullBaseEquiv k l φ hd s).val := by
  obtain ⟨U, hU⟩ := Horizontal.prolong (A := A) t.val
  have hu : U.comap (algebraMap K A) = s.val := by
    rw [← restrict_in_tower (G := D), hU, ht]
  let u : Flags K A := ⟨U, by rw [ValueRankAtLeast, hu]; exact s.property⟩
  let v : Flags D A := ⟨U, by rw [ValueRankAtLeast, hU]; exact t.property⟩
  rw [← fullBaseEquiv_restrict k l ψ he t v hU, restrict_in_tower,
    fullRankEquiv_tower k l φ ψ hψ hd he u v rfl, fullBaseEquiv_restrict k l φ hd s u hu]

include hψ in
/-- The analogous compatibility for divisors of the ground fields. -/
theorem divisorialBaseEquiv_tower (s : Base k K) (t : Base k D)
    (ht : t.val.comap (algebraMap K D) = s.val) :
    (divisorialBaseEquiv k l ψ t).val.comap (algebraMap L C) =
      (divisorialBaseEquiv k l φ s).val := by
  obtain ⟨v, hv⟩ := divisorAbove (A := A) k t
  have hu : v.val.comap (algebraMap K A) = s.val := by
    rw [← restrict_in_tower (G := D), hv, ht]
  let u : Divs k K A := ⟨v.val, by rw [hu]; exact s.property⟩
  rw [← divisorialBaseEquiv_restrict k l ψ t v hv, restrict_in_tower,
    divisorialEquiv_tower k l φ ψ hψ u v rfl, divisorialBaseEquiv_restrict k l φ s u hu]

end Nyll.NeukirchUchida.Positive
