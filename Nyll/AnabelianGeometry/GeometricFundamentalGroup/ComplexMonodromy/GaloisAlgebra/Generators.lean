/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.GaloisAlgebra.Normalization
public import Mathlib.RingTheory.RingHom.Etale

/-!
# Bounds for generators after normalization

A uniform bound on the numbers of generators of the groups acting on
integral covers of the affine line gives the same bound for the Galois
groups of function field extensions whose normalizations are étale on
the given principal open.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Polynomial
open scoped Normalization

universe u

/-- Specialize the generator bound for integral Galois algebras to
the normalization in a finite Galois extension. -/
theorem exists_generators_of_etale_normalization
    {K L : Type*} {E : Type u} [Field K] [Field L] [Field E]
    [Algebra K[X] L] [IsFractionRing K[X] L] [Algebra L E] [Algebra K[X] E]
    [IsScalarTower K[X] L E] [FiniteDimensional L E] [IsGalois L E]
    {r : K[X]} {d : ℕ} (hgen : ∀ (B : Type u) [CommRing B] [Algebra K B] [Algebra K[X] B]
      [IsScalarTower K K[X] B] [IsDomain B] [IsNoetherianRing B] [Algebra.IsIntegral K[X] B]
      (G : Type u) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G K B]
      [IsGaloisGroup G K[X] B], Function.Injective (algebraMap K[X] B) →
        (Localization.awayMap (algebraMap K[X] B) r).Etale →
        ∃ t : Finset G, t.card ≤ d ∧ Subgroup.closure (t : Set G) = ⊤)
    (het : RingHom.Etale (R := Localization.Away r)
      (S := Localization.Away (algebraMap K[X] (integralClosure K[X] E) r))
      (Localization.awayMap (algebraMap K[X] (integralClosure K[X] E)) r)) :
    ∃ t : Finset Gal(E/L), t.card ≤ d ∧ Subgroup.closure (t : Set Gal(E/L)) = ⊤ := by
  have := Normalization.isNoetherianRing (K := K) (L := L) (E := E)
  exact hgen (integralClosure K[X] E) Gal(E/L) (Normalization.algebraMap_injective
    (K := K) (L := L) (E := E)) het

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
