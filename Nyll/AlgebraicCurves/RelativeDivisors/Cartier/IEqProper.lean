/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv

/-! # Hilbert families with finite support over a field -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

/-- A finite support on a proper scheme over a field determines a single rank. -/
theorem existsRankOfSupportFinite {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p]
    (I : X.IdealSheafData) (hfin : (I.support : Set X).Finite) :
    ∃ r, Stacks.Morphisms.IsFiniteLocallyFreeOfRank (I.subschemeι ≫ p) r := by
  let q := I.subschemeι ≫ p
  have : Finite ↥I.subscheme := by
    apply (Set.finite_range_iff I.subschemeι.injective).mp
    rwa [I.range_subschemeι]
  have : LocallyQuasiFinite q :=
    LocallyQuasiFinite.of_finite_preimage_singleton q (fun _ => Set.toFinite _)
  have : IsFinite q := IsFinite.of_isProper_of_locallyQuasiFinite q
  let z : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  refine ⟨q.finrank z, ?_⟩
  exact (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq q _).mpr
    (fun y => congrArg q.finrank (Subsingleton.elim y z))

theorem exists_I_eq_of_isProper_of_support_finite
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f]
    {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ S)
    (I : (pullback f x).IdealSheafData) (hfin : (I.support : Set ↥(pullback f x)).Finite) :
    ∃ (r : ℕ) (D : RelEffCartierDiv f r x), D.I = I := by
  obtain ⟨r, rank⟩ := existsRankOfSupportFinite (pullback.snd f x) I hfin
  exact ⟨r, ofFiniteLocallyFreeOfRank f x I r rank, rfl⟩

end AlgebraicGeometry.RelEffCartierDiv
