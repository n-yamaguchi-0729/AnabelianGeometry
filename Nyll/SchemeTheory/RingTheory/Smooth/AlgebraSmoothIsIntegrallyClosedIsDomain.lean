/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

/-
NYLL credit covers local additions and compilation.
-/

module

public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import StacksFrontier.RingTheory.Smooth.Normal

/-!
# Integral closedness of smooth algebras that are domains
-/

public section

universe u v

theorem Algebra.Smooth.isIntegrallyClosed_of_isDomain
    (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (S : Type v) [CommRing S] [IsDomain S] [Algebra R S] [Algebra.Smooth R S] :
    IsIntegrallyClosed S :=
  (Algebra.isNormalRing_of_smooth R S (IsNormalRing.of_isIntegrallyClosed R)).isIntegrallyClosed
