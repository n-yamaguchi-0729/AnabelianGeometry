/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.AbsoluteGaloisSolvableSlimness
public import Nyll.GaloisCohomology.FieldTheory.AbFaithfulness.FinitelyGeneratedConsequences
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedPositiveChar
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedRoots
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# Slim solvable Galois quotients of finitely generated fields
-/

@[expose] public section

namespace AbFaithfulness

open ProCGroups.FiniteStepSolvableQuotients

universe u v

/-- Every infinite field finitely generated over its prime
field has slim finite-step solvable absolute Galois quotients. -/
theorem finitelyGenerated_finiteStepSolvable_slim
    (K : Type u) [Field K] [Infinite K] (hfg : Field.FG K) :
    ∀ m : ℕ, 2 ≤ m → IsSlim (MaxSolvQuot Gal(AlgebraicClosure K/K) m) := by
  apply absoluteGalois_finiteStepSolvable_slim_of_roots_and_artinSchreier K
    (finitelyGenerated_isAbFaithful K hfg)
  · intro L hL p hp _hne
    have : FiniteDimensional K L := hL
    have : Fact p.Prime := ⟨hp⟩
    exact FieldTheory.finite_primaryComponent_finiteExtension_of_fg K hfg L p
  · exact FieldTheory.exists_not_artinSchreier_of_fg_posChar K hfg

end AbFaithfulness
