/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.GaussReduction
public import Nyll.NeukirchUchida.Rigid.GaussExpansion
public import Nyll.NeukirchUchida.Horizontal.ResidueExtension
public import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Residually transcendental extensions of a rational function field

Choose a rational function of least degree whose residue is transcendental.
Lower degree coefficient ratios have algebraic residues by minimality, so
the chosen residue generates the entire extension over the relative
algebraic closure of the residue field of the constants.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open Polynomial IntermediateField IsLocalRing Horizontal

variable {F E : Type*} [Field F] [Field E] [Algebra F E] (V : ValuationSubring E)

local notation "k" => ResidueField (V.comap (algebraMap F E))
local notation "C₀" => algebraicClosure k (ResidueField V)

/-- The residue extension of a rational function field is ruled whenever
it is not algebraic. No discreteness or characteristic assumption is required. -/
theorem rational_residue {t : E} (ht : F⟮t⟯ = ⊤)
    (hn : ¬ Algebra.IsAlgebraic k (ResidueField V)) :
    ∃ z : ResidueField V, Transcendental C₀ z ∧ C₀⟮z⟯ = ⊤ := by
  classical
  let S (n : ℕ) := ∃ (x : V) (p q : F[X]), p.natDegree ≤ n ∧ q.natDegree ≤ n ∧
    aeval t q ≠ 0 ∧ (x : E) = aeval t p / aeval t q ∧ Transcendental k (residue V x)
  have hs : ∃ n, S n := by
    obtain ⟨z, hz⟩ := not_forall.mp (show ¬∀ z : ResidueField V, IsAlgebraic k z from
      fun h ↦ hn ⟨h⟩)
    obtain ⟨x, rfl⟩ := residue_surjective z
    obtain ⟨p, q, he⟩ := (mem_adjoin_simple_iff F (x : E)).mp
      (show (x : E) ∈ F⟮t⟯ by rw [ht]; trivial)
    refine ⟨_, x, p, q, le_max_left _ _, le_max_right _ _, ?_, he, hz⟩
    intro hq
    rw [hq, div_zero] at he
    rw [show x = 0 from Subtype.ext he, map_zero] at hz
    exact hz isAlgebraic_zero
  obtain ⟨x, p, q, hp, hq, hq₀, he, hx⟩ := Nat.find_spec hs
  have hin : (x : E) ∉ Set.range (algebraMap F E) := by
    rintro ⟨a, ha⟩
    let b : V.comap (algebraMap F E) :=
      ⟨a, by rw [ValuationSubring.mem_comap, ha]; exact x.property⟩
    apply hx
    have eq : algebraMap k (ResidueField V) (residue _ b) = residue V x :=
      congrArg (residue V) (Subtype.ext ha)
    rw [← eq]
    exact isAlgebraic_algebraMap _
  have ht' := hx.extendScalars C₀
  refine ⟨residue V x, ht', top_unique fun z _ ↦ ?_⟩
  obtain ⟨y, rfl⟩ := residue_surjective z
  obtain ⟨P, Q, hQ, hE, h⟩ := bounded_expansion ht hin hq₀
    ((eq_div_iff hq₀).mp he).symm hp hq (y : E)
  let T := {a : E | ∃ f : F[X], f.natDegree < Nat.find hs ∧ a = aeval t f}
  refine residue_rational V ht' hQ hE T h ?_
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hg₀ d hd
  have halg : IsAlgebraic k (residue V d) := by
    by_contra htr
    exact Nat.find_min hs (max_lt hf hg) ⟨d, f, g, le_max_left _ _, le_max_right _ _, hg₀,
      hd, htr⟩
  exact ⟨⟨_, mem_algebraicClosure_iff.mpr halg⟩, rfl⟩

end Nyll.NeukirchUchida.Rigid
