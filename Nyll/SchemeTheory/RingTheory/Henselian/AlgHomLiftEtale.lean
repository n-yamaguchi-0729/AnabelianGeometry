/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Unramified.LocalStructure
public import StacksFrontier.RingTheory.Henselian.EtaleLifting.IndEtale

/-! # Lifting points of étale algebras over a henselian local ring -/

@[expose] public section

universe u v

/-- A residue field point of an étale algebra over a henselian local ring lifts
to a point over the local ring. -/
theorem HenselianLocalRing.exists_algHom_lift_of_etale
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    (S : Type v) [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (φ : S →ₐ[R] IsLocalRing.ResidueField R) :
    ∃ ψ : S →ₐ[R] R, ∀ s : S, algebraMap R (IsLocalRing.ResidueField R) (ψ s) = φ s :=
  (HenselianLocalRing.existsUnique_algHom_residue_of_etale (S := R) φ).exists
