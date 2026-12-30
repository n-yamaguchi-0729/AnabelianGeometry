/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.RingHom.Etale

/-!
# Recovering global etaleness from target localizations

For an algebra of finite presentation it suffices to check formal etaleness
at the maximal ideals of the target. We also allow the source to be localized
at the contracted ideal, as needed for maps of stalks.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

universe uR uS

/-- For a finite-presentation algebra, it is enough to be formally etale at
every maximal ideal of the target.  Openness of the etale locus propagates
the property from a maximal ideal to every prime below it. -/
theorem etale_of_isEtaleAt_all_maximalIdeals
    {R : Type uR} {S : Type uS}
    [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S]
    (hlocal : ∀ (Q : Ideal S), [Q.IsMaximal] → Algebra.IsEtaleAt R Q) :
    Algebra.Etale R S := by
  rw [← Algebra.etaleLocus_eq_univ_iff_etale]
  apply Set.eq_univ_iff_forall.mpr
  intro q
  obtain ⟨Q, hQ, hqQ⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
  let : Q.IsPrime := hQ.isPrime
  let Q' : PrimeSpectrum S := ⟨Q, inferInstance⟩
  have hQ' : Q' ∈ Algebra.etaleLocus R S := by
    change Algebra.IsEtaleAt R Q
    exact hlocal Q
  exact Algebra.isOpen_etaleLocus.stableUnderGeneralization
    ((PrimeSpectrum.le_iff_specializes q Q').mp hqQ) hQ'

/-- Test formal etaleness at the local maps over target maximal ideals. -/
theorem etale_of_formallyEtale_localizationsAtPrime_all_maximalIdeals
    {R : Type uR} {S : Type uS}
    [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S]
    (hlocal : ∀ (Q : Ideal S), [Q.IsMaximal] →
      let p := Q.under R
      letI : Algebra (Localization.AtPrime p) (Localization.AtPrime Q) :=
        Localization.AtPrime.algebraOfLiesOver p Q
      Algebra.FormallyEtale (Localization.AtPrime p)
        (Localization.AtPrime Q)) :
    Algebra.Etale R S := by
  apply etale_of_isEtaleAt_all_maximalIdeals
  intro Q _
  let p := Q.under R
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime Q) :=
    Localization.AtPrime.algebraOfLiesOver p Q
  let : Algebra.FormallyEtale (Localization.AtPrime p)
      (Localization.AtPrime Q) := hlocal Q
  let : Algebra.FormallyEtale R (Localization.AtPrime p) :=
    Algebra.FormallyEtale.of_isLocalization p.primeCompl
  exact Algebra.FormallyEtale.comp R (Localization.AtPrime p)
    (Localization.AtPrime Q)

/-- A finite algebra over a Noetherian ring gives a particularly direct
literal-away-map criterion.  The finite-presentation input for the map of
away localizations is constructed internally; it remains only to prove
formal etaleness after localizing at every target maximal ideal and its
contraction. -/
theorem localization_awayMap_etale_of_formallyEtale_localizationsAtPrime_all_maximalIdeals
    {A : Type uR} {B : Type uS}
    [CommRing A] [CommRing B] [IsNoetherianRing A]
    [Algebra A B] [Module.Finite A B]
    (f : A)
    (hlocal :
      let S := Localization.Away f
      let fB := algebraMap A B f
      let T := Localization.Away fB
      let mapST : S →+* T := Localization.awayMap (algebraMap A B) f
      letI : Algebra S T := mapST.toAlgebra
      ∀ (Q : Ideal T), [Q.IsMaximal] →
        let p := Q.under S
        letI : Algebra (Localization.AtPrime p) (Localization.AtPrime Q) :=
          Localization.AtPrime.algebraOfLiesOver p Q
        Algebra.FormallyEtale (Localization.AtPrime p)
          (Localization.AtPrime Q)) :
    (Localization.awayMap (algebraMap A B) f).Etale := by
  let S := Localization.Away f
  let fB : B := algebraMap A B f
  let T := Localization.Away fB
  let mapST : S →+* T := Localization.awayMap (algebraMap A B) f
  let : Algebra S T := mapST.toAlgebra
  let : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A S T := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change algebraMap A T a = mapST (algebraMap A S a)
    rw [IsScalarTower.algebraMap_apply A B T]
    simp only [IsLocalization.Away.map, IsLocalization.map_eq, T, fB, S, mapST]
  let : Module.Finite S T :=
    Module.Finite.of_isLocalization A B (Submonoid.powers f)
  let : Module.FinitePresentation S T :=
    Module.finitePresentation_of_finite S T
  let : Algebra.FinitePresentation S T :=
    Algebra.FinitePresentation.of_finitePresentation S T
  exact etale_of_formallyEtale_localizationsAtPrime_all_maximalIdeals
    (R := S) (S := T) hlocal

end EtaleFundamentalGroups

end
