/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.FundamentalGroup.Abhyankar.KummerAlgebra
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SplitCoverSemilinearInvariants
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SplitKummerCoverOrbits
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.StrictHenselianCoverSplitting

/-! # Invariants of a finite étale cover of a strictly Henselian Kummer chart -/

public section

noncomputable section

open MulAction Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

local notation "RootChart[" a "," n "]" => AdjoinRoot (X ^ n - C a)

/-- At a strictly Henselian point, a finite étale cover of the root chart
with a compatible scaling action has invariant algebra given by lower-degree
root charts on the orbits of its actual closed fibre. -/
theorem exists_strictHenselianKummerInvariants_algEquiv_pi
    (R E : Type u) [CommRing R] [IsDomain R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] [CommRing E] [Algebra R E]
    (a : R) (ha : a ∈ IsLocalRing.maximalIdeal R) (n : ℕ) (hn : 0 < n)
    [IsDomain RootChart[a,n]] [Algebra RootChart[a,n] E]
    [IsScalarTower R RootChart[a,n] E] [Module.Finite RootChart[a,n] E]
    [Algebra.Etale RootChart[a,n] E]
    (ρ : rootsOfUnity n R →* (E ≃ₐ[R] E))
    (hρ : ∀ g d, ρ g (algebraMap RootChart[a,n] E d) =
      algebraMap RootChart[a,n] E (kummerRootScalingMulHom a n g d)) :
    let S := ⨅ g : rootsOfUnity n R, AlgHom.equalizer (ρ g).toAlgHom (AlgHom.id R E)
    ∃ (Ω : Type u) (_ : Finite Ω) (m : Ω → ℕ), (∀ ω, 0 < m ω ∧ m ω ∣ n) ∧
      Nonempty (S ≃ₐ[R] ((ω : Ω) → RootChart[a,m ω])) := by
  intro S
  let D := RootChart[a,n]
  let : NeZero n := ⟨hn.ne'⟩
  let : StrictlyHenselianLocalRing R := { toIsSepClosed := inferInstance }
  let : StrictlyHenselianLocalRing D :=
    AlgebraicGeometry.Abhyankar.strictlyHenselianLocalRing R n ha
  let k := IsLocalRing.ResidueField D
  let I := PrimeSpectrum (k ⊗[D] E)
  obtain ⟨s, _⟩ := exists_finiteEtale_strictHenselian_algEquiv_pi D E
  let X := CommAlgCat.FiniteEtale.of D E
  let F := CommAlgCat.FiniteEtale.baseChange D k
  let : IsArtinianRing (k ⊗[D] E) := inferInstanceAs (IsArtinianRing (F.obj X))
  let : Finite I := inferInstanceAs (Finite (PrimeSpectrum (k ⊗[D] E)))
  obtain ⟨A, e, _⟩ := exists_semilinearInvariantsAlgEquiv_of_split s _ ρ hρ
  let : MulAction (rootsOfUnity n R) I := A
  obtain ⟨m, hm, ⟨f⟩⟩ := exists_splitKummerCoverInvariantAlgEquiv_pi (J := I) a hn
  exact ⟨orbitRel.Quotient (rootsOfUnity n R) I, inferInstance, m, hm, ⟨e.trans f⟩⟩

end EtaleFundamentalGroups.Kummer
