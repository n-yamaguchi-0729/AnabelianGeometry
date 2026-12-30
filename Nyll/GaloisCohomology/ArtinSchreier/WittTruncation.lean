/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ArtinSchreier.WittCharacters

/-! # Naturality of truncation for Witt vectors and constant characters -/

@[expose] public section

noncomputable section

namespace TruncatedWittVector

/-- Truncation commutes with a map of coefficient rings. -/
theorem truncate_map {p m n : ℕ} [Fact p.Prime] (h : m ≤ n)
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : TruncatedWittVector p n R) :
    truncate h (map f a) = map f (truncate h a) := by
  apply TruncatedWittVector.ext
  intro i
  rw [coeff_truncate, map_coeff, map_coeff, coeff_truncate]

end TruncatedWittVector

namespace ArtinSchreierWittTheory

/-- The Witt constant at shorter length is the canonical cyclic reduction.
Uniqueness of ring maps from `ZMod` avoids a coordinate computation. -/
theorem truncate_constantCast {p m n : ℕ} [Fact p.Prime] (h : m ≤ n)
    (R : Type*) [CommRing R] [CharP R p] (z : ZMod (p ^ n)) :
    TruncatedWittVector.truncate h (constantCast p n R z) =
      constantCast p m R (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) z) := by
  exact congrArg (fun f : ZMod (p ^ n) →+* TruncatedWittVector p m R => f z)
    (Subsingleton.elim
      ((TruncatedWittVector.truncate h).comp (constantCast p n R))
      ((constantCast p m R).comp
        (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)))))

end ArtinSchreierWittTheory
