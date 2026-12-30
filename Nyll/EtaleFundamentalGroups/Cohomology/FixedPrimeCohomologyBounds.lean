/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.FixedPrimeDeckFaithfulness
public import Nyll.ProCGroups.Abelian.FixedPrimeCharacterBounds
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1Comparison
public import Mathlib.Algebra.Group.Equiv.TypeTags

/-!
# Actual finite H1 bounds without a coprime-index hypothesis

The unnormalized transfer places the index multiple of every invariant class in the actual
pullback image. The kernel is measured by characters with values in the actual gcd roots of
unity. Both sides are actual derived etale H1 groups; no comparison or geometric rank is
assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry

namespace EtaleFundamentalGroups.Cohomology

/-- The actual finite H1 comparison with any specified discrete realization of its
coefficient group. This keeps the target topology distinct from the chosen type tag. -/
noncomputable def finiteH1CharacterEquivOfDiscrete
    {X : Scheme} [ConnectedSpace X] (C : AddCommGrpCat.{0}) [Finite C]
    {B : Type} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    (e : Multiplicative C ≃* B)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ X) :
    Sheaf.H.{0} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj C) 1 ≃+
      Additive (Aut (FiniteEtale.fiber geom) →ₜ* B) := by
  let : TopologicalSpace (Multiplicative C) := ⊥
  let : DiscreteTopology (Multiplicative C) := ⟨rfl⟩
  let ec : Multiplicative C →ₜ* B :=
    ⟨e.toMonoidHom, continuous_of_discreteTopology⟩
  let ei : B →ₜ* Multiplicative C :=
    ⟨e.symm.toMonoidHom, continuous_of_discreteTopology⟩
  let E : (Aut (FiniteEtale.fiber geom) →ₜ* Multiplicative C) ≃*
      (Aut (FiniteEtale.fiber geom) →ₜ* B) :=
    { toFun χ := ec.comp χ
      invFun χ := ei.comp χ
      left_inv χ := by ext g; exact e.symm_apply_apply (χ g)
      right_inv χ := by ext g; exact e.apply_symm_apply (χ g)
      map_mul' χ ψ := by ext g; exact e.map_mul (χ g) (ψ g) }
  exact (finiteH1CharacterEquiv C geom).trans E.toAdditive

/-- Trivial deck action bounds actual finite H1 by the downstairs H1 and the actual
gcd-coefficient H1 upstairs. The coefficient order may divide the covering degree. -/
theorem natCard_finiteH1_le_gcd_mul_of_deckInvariant
    {S : Scheme} [ConnectedSpace S]
    (A : FiniteEtale S) [IsGalois A] [ConnectedSpace A.left]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ A.left)
    {K : Type} [CommMonoid K] [TopologicalSpace Kˣ] [DiscreteTopology Kˣ]
    (n : ℕ) [Finite (rootsOfUnity n K)]
    [Finite (rootsOfUnity ((pointedCoverOpenSubgroup A geom).toSubgroup.index.gcd n) K)]
    [Finite (Sheaf.H.{0}
      ((constantSheaf S.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (Additive (rootsOfUnity n K)))) 1)]
    [Finite (Sheaf.H.{0}
      ((constantSheaf A.left.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (Additive (rootsOfUnity n K)))) 1)]
    [Finite (Sheaf.H.{0}
      ((constantSheaf A.left.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (Additive
          (rootsOfUnity ((pointedCoverOpenSubgroup A geom).toSubgroup.index.gcd n) K)))) 1)]
    (hinv : ∀ (σ : Aut A) c,
      constantCohomologyPullback σ.asIso.hom.left
        (AddCommGrpCat.of (Additive (rootsOfUnity n K))) 1 c = c) :
    Nat.card (Sheaf.H.{0}
      ((constantSheaf A.left.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (Additive (rootsOfUnity n K)))) 1) ≤
      Nat.card (Sheaf.H.{0}
        ((constantSheaf A.left.smallEtaleTopology AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of (Additive
            (rootsOfUnity ((pointedCoverOpenSubgroup A geom).toSubgroup.index.gcd n) K)))) 1) *
      Nat.card (Sheaf.H.{0}
        ((constantSheaf S.smallEtaleTopology AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of (Additive (rootsOfUnity n K)))) 1) := by
  let d := (pointedCoverOpenSubgroup A geom).toSubgroup.index
  let C := AddCommGrpCat.of (Additive (rootsOfUnity n K))
  let D := AddCommGrpCat.of (Additive (rootsOfUnity (d.gcd n) K))
  let eC : Multiplicative C ≃* rootsOfUnity n K := MulEquiv.refl _
  let eD : Multiplicative D ≃* rootsOfUnity (d.gcd n) K := MulEquiv.refl _
  let ES :=
    (finiteH1CharacterEquivOfDiscrete (X := S) C eC (geom ≫ A.hom)).toMultiplicativeLeft
  let EA := (finiteH1CharacterEquivOfDiscrete (X := A.left) C eC geom).toMultiplicativeLeft
  let ED := (finiteH1CharacterEquivOfDiscrete (X := A.left) D eD geom).toMultiplicativeLeft
  have : Finite (Aut (FiniteEtale.fiber (geom ≫ A.hom)) →ₜ* rootsOfUnity n K) :=
    Finite.of_injective ES.symm ES.symm.injective
  have : Finite (Aut (FiniteEtale.fiber geom) →ₜ* rootsOfUnity n K) :=
    Finite.of_injective EA.symm EA.symm.injective
  have : Finite (Aut (FiniteEtale.fiber geom) →ₜ* rootsOfUnity (d.gcd n) K) :=
    Finite.of_injective ED.symm ED.symm.injective
  let f : (Aut (FiniteEtale.fiber (geom ≫ A.hom)) →ₜ* rootsOfUnity n K) →*
      (Aut (FiniteEtale.fiber geom) →ₜ* rootsOfUnity n K) :=
    EA.toMonoidHom.comp
      ((constantCohomologyPullback A.hom C 1).toMultiplicative.comp ES.symm.toMonoidHom)
  have htransfer : ∀ y : Aut (FiniteEtale.fiber geom) →ₜ* rootsOfUnity n K,
      ∃ x, f x = y ^ d := by
    intro y
    let c := (EA.symm y).toAdd
    obtain ⟨b, hb⟩ := exists_constantH1Pullback_eq_index_nsmul_of_deckInvariant
      A geom C c (fun σ => hinv σ c)
    refine ⟨ES (Multiplicative.ofAdd b), ?_⟩
    change EA (Multiplicative.ofAdd
      (constantCohomologyPullback A.hom C 1
        (ES.symm (ES (Multiplicative.ofAdd b))).toAdd)) = y ^ d
    rw [ES.symm_apply_apply]
    change EA (Multiplicative.ofAdd (constantCohomologyPullback A.hom C 1 b)) = y ^ d
    rw [hb]
    change EA ((EA.symm y) ^ d) = y ^ d
    rw [map_pow, EA.apply_symm_apply]
  have hbound := ProCGroups.Abelian.natCard_le_of_power_range_le f d
    (Nat.card (Aut (FiniteEtale.fiber geom) →ₜ* rootsOfUnity (d.gcd n) K))
    htransfer (ProCGroups.Abelian.natCard_rootsCharacter_powerKernel_le n d)
  have hS := Nat.card_congr ES.toEquiv
  have hA := Nat.card_congr EA.toEquiv
  have hD := Nat.card_congr ED.toEquiv
  rw [← hS, ← hA, ← hD] at hbound
  exact hbound

end EtaleFundamentalGroups.Cohomology
