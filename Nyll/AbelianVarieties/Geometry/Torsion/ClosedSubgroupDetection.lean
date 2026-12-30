/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Geometry.Subgroups
public import Nyll.AbelianVarieties.Geometry.Torsion.Bounds
public import Nyll.SchemeTheory.Morphisms.ClosedImmersionLift
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair

/-!
# Closed subgroups containing all torsion

A closed subgroup of an abelian variety in characteristic zero which contains
every finite-order geometric point has the same underlying space as the variety.
The proof uses the actual reduced identity component, its finite coset covering,
and multiplication-kernel cardinalities. No density or Tate-faithfulness
hypothesis is required.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NeronModelInfra Topology

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

open AbelianVarieties.NOSProofs.ConnectedTorsionBounds.TorsionProperReduction
  (Tors isTorsionPoint_iff_pow_eq_one)

private theorem relativeDimension_lt_of_closedImmersion_range_ne_univ
    (k : Type u) [Field k] {A H : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of k)) [IsIntegral A]
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (i : H ⟶ A) [IsClosedImmersion i] (h : ℕ)
    (hdim : topologicalKrullDim H = h) (hne : Set.range i ≠ Set.univ) : h < g := by
  have hiDim : topologicalKrullDim ↥(Set.range i) = h :=
    ((IsHomeomorph.topologicalKrullDim_eq _
      i.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph).symm).trans hdim
  have hdrop := IsIrreducible.topologicalKrullDim_add_one_le_of_isClosed_of_ne
    (IrreducibleSpace.isIrreducible_univ A) i.isClosedEmbedding.isClosed_range
    (Set.subset_univ _) hne
  have hbound : topologicalKrullDim ↥(Set.univ : Set A) ≤ g :=
    (topologicalKrullDim_subspace_le A _).trans
      (SmoothOfRelativeDimension.topologicalKrullDim_le f g)
  rw [hiDim] at hdrop
  have hle : ((h : ℕ∞) : WithBot ℕ∞) + 1 ≤ ((g : ℕ∞) : WithBot ℕ∞) :=
    hdrop.trans hbound
  have hle' : (h : ℕ∞) + 1 ≤ (g : ℕ∞) := by
    rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe] at hle
    exact hle
  have hle'' : h + 1 ≤ g := by exact_mod_cast hle'
  omega

/-- A closed subgroup of an abelian variety in characteristic zero cannot be
proper if it contains all of the variety's finite-order points. Containment is
expressed for the actual closed immersion and actual relative group law. -/
theorem range_eq_univ_of_contains_all_torsion
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k))
    [IsProper f] [ConnectedSpace A]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {H : Scheme.{u}} (i : H ⟶ A) [IsClosedImmersion i]
    (LH : RelativeGroupLaw k (i ≫ f))
    (hi : IsHom LH L (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
    (htors : ∀ (n : ℕ), n ≠ 0 →
      ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
        L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of k))) n x →
          x.val (IsLocalRing.closedPoint k) ∈ Set.range i) :
    Set.range i = Set.univ := by
  classical
  have : Smooth f := SmoothOfRelativeDimension.smooth g f
  have : IsIntegral A := isIntegral_of_smooth_of_preconnectedSpace f
  have hHcomm : LH.IsCommutative := by
    intro T t x y
    have hinj : Function.Injective (fun z : SchemeHomOver t (i ≫ f) =>
        NeronModelInfra.schemeHomOverComp z (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) := by
      intro a b hab
      exact Subtype.ext ((cancel_mono i).1 (congrArg Subtype.val hab))
    apply hinj
    change NeronModelInfra.schemeHomOverComp (LH.mul t x y)
        (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
      NeronModelInfra.schemeHomOverComp (LH.mul t y x)
        (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)
    rw [hi, hi, hc]
  obtain ⟨H₀, j, L₀, h, hj, hirr, hsm, _, _, _, hdim, hjhom, hjcomm,
      C, hCfin, hcoset⟩ :=
    exists_isClosedImmersion_smoothOfRelativeDimension_range_eq_connectedComponent_of_perfectField
      k LH
  have : IsClosedImmersion j := hj
  have : IrreducibleSpace H₀ := hirr
  have : SmoothOfRelativeDimension h (j ≫ i ≫ f) := hsm
  have h₀comm : L₀.IsCommutative := hjcomm hHcomm
  have hA : AbelianSchemePropertyBundle k f :=
    ⟨⟨inferInstance, inferInstance, fun s => by
      have heq : f ⁻¹' {s} = Set.univ :=
        Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
      rw [heq]
      exact isConnected_univ⟩, ⟨L⟩⟩
  have hA₀ : AbelianSchemePropertyBundle k (j ≫ i ≫ f) :=
    ⟨⟨SmoothOfRelativeDimension.smooth h _, inferInstance, fun s => by
      have heq : (j ≫ i ≫ f) ⁻¹' {s} = Set.univ :=
        Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
      rw [heq]
      exact isConnected_univ⟩, ⟨L₀⟩⟩
  by_contra hne
  have hji : Set.range (j ≫ i) ≠ Set.univ := by
    intro heq
    apply hne
    apply Set.eq_univ_of_univ_subset
    rw [← heq]
    rintro _ ⟨z, rfl⟩
    exact ⟨j z, (Scheme.Hom.comp_apply _ _ _).symm⟩
  have hhg : h < g :=
    relativeDimension_lt_of_closedImmersion_range_ne_univ k f g (j ≫ i) h hdim hji
  let instA : CommGroup (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :=
    L.pointCommGroup hc (𝟙 _)
  let instH : CommGroup (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f)) :=
    LH.pointCommGroup hHcomm (𝟙 _)
  let instH₀ : Group (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (j ≫ i ≫ f)) :=
    L₀.pointGroup (𝟙 _)
  let ι : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f) →*
      SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f :=
    MonoidHom.mk' (fun y => NeronModelInfra.schemeHomOverComp y ⟨i, rfl⟩)
      (fun x y => hi (𝟙 _) x y)
  have hι : Function.Injective ι := by
    intro x y hxy
    exact Subtype.ext ((cancel_mono i).1 (congrArg Subtype.val hxy))
  let ι₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (j ≫ i ≫ f) →*
      SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f) :=
    MonoidHom.mk' (fun y => NeronModelInfra.schemeHomOverComp y ⟨j, rfl⟩)
      (fun x y => hjhom (𝟙 _) x y)
  have hι₀ : Function.Injective ι₀ := by
    intro x y hxy
    exact Subtype.ext ((cancel_mono j).1 (congrArg Subtype.val hxy))
  let n : ℕ := Nat.card C + 1
  have hn : 0 < n := Nat.succ_pos _
  have hnk : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have eA : {x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f //
        L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of k))) n x} ≃
      Tors (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) n :=
    Equiv.subtypeEquivRight fun x =>
      isTorsionPoint_iff_pow_eq_one L (𝟙 _) n x
  have e₀ : {x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (j ≫ i ≫ f) //
        L₀.IsTorsionPoint (𝟙 (Spec (CommRingCat.of k))) n x} ≃
      Tors (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (j ≫ i ≫ f)) n :=
    Equiv.subtypeEquivRight fun x =>
      isTorsionPoint_iff_pow_eq_one L₀ (𝟙 _) n x
  have hcardA : Nat.card (Tors (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) n) =
      n ^ (2 * g) := by
    rw [← Nat.card_congr eA]
    exact natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero k f L hc hA g n hnk
  have hcard₀ : Nat.card (Tors (SchemeHomOver (𝟙 (Spec (CommRingCat.of k)))
      (j ≫ i ≫ f)) n) = n ^ (2 * h) := by
    rw [← Nat.card_congr e₀]
    exact natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero k (j ≫ i ≫ f) L₀ h₀comm hA₀ h n hnk
  have : Finite (Tors (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (j ≫ i ≫ f)) n) :=
    Nat.finite_of_card_ne_zero (by rw [hcard₀]; exact pow_ne_zero _ hn.ne')
  have hcov : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f),
      ∃ c ∈ C, ∃ a, x = c * ι₀ a := hcoset
  obtain ⟨hfiniteH, hbound⟩ :=
    AbelianVarieties.NOSProofs.TorsionBounds.ComponentCount.finite_tors_and_natCard_tors_le_mul
      ι₀ hι₀ C hCfin hcov n
  have : Finite (Tors (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f)) n) := hfiniteH
  let τ : Tors (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f)) n →
      Tors (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) n :=
    fun x => ⟨ι x.val, by rw [← map_pow, x.property, map_one]⟩
  have hτ : Function.Surjective τ := by
    intro x
    have hxTors : L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of k))) n x.val :=
      (isTorsionPoint_iff_pow_eq_one L (𝟙 _) n x.val).mpr x.property
    have hrange : Set.range x.val.val ⊆ Set.range i := by
      rintro _ ⟨p, rfl⟩
      rw [Subsingleton.elim p (IsLocalRing.closedPoint k)]
      exact htors n hn.ne' x.val hxTors
    obtain ⟨y, hy, _⟩ :=
      IsClosedImmersion.existsUnique_comp_eq_of_range_subset_of_isReduced i x.val.val hrange
    let yPt : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f) :=
      ⟨y, by rw [← Category.assoc, hy]; exact x.val.property⟩
    have hyPt : ι yPt = x.val := Subtype.ext hy
    have hyTors : yPt ^ n = 1 := by
      apply hι
      rw [map_pow, map_one, hyPt]
      exact x.property
    exact ⟨⟨yPt, hyTors⟩, Subtype.ext hyPt⟩
  have hle : n ^ (2 * g) ≤ Nat.card C * n ^ (2 * h) := by
    rw [← hcardA, ← hcard₀]
    exact (Nat.card_le_card_of_surjective τ hτ).trans hbound
  have hlt : Nat.card C * n ^ (2 * h) < n * n ^ (2 * h) :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hn _)
  have hpow : n * n ^ (2 * h) ≤ n ^ (2 * g) := by
    rw [Nat.mul_comm n, ← pow_succ]
    exact Nat.pow_le_pow_right hn (by omega)
  exact (hlt.trans_le hpow).not_ge hle

end GoodReductionJacobian.RelativeGroupLaw
