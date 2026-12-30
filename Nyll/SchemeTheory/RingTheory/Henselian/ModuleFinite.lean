/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Henselian.QuasiFinite

/-! # Henselianity of finite local algebras -/

@[expose] public section

universe u v

/-- A finite local algebra over a henselian local ring is henselian. -/
theorem HenselianLocalRing.of_moduleFinite_of_isLocalRing
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {S : Type v} [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Finite R S] :
    HenselianLocalRing S :=
  ((HenselianLocalRing.henselianLocalRing_and_finite_of_finite_of_quasiFiniteAt.{u, v, v}
    R).2.1 S inferInstance).1
