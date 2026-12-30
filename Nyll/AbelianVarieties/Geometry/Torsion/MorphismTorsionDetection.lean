/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Geometry.Torsion.ClosedSubgroupDetection
public import Nyll.AbelianVarieties.Geometry.SubgroupClosure
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Actual group morphisms detected by torsion

Two homomorphisms from an abelian variety in characteristic zero to a
separated relative group are equal if they agree on all finite-order points.
The closed subgroup used in the proof is constructed from the actual relative
categorical equalizer of the two morphisms. Torsion density and faithfulness
are conclusions, not additional input properties.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

private theorem mem_range_relativeEqualizer_iff
    (k : Type u) [Field k] {A B : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of k)} {b : B ⟶ Spec (CommRingCat.of k)}
    [IsSeparated b] (φ ψ : SchemeHomOver f b)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    x.val (IsLocalRing.closedPoint k) ∈
        Set.range (equalizer.ι
          (Over.homMk φ.val φ.property : Over.mk f ⟶ Over.mk b)
          (Over.homMk ψ.val ψ.property : Over.mk f ⟶ Over.mk b)).left ↔
      NeronModelInfra.schemeHomOverComp x φ = NeronModelInfra.schemeHomOverComp x ψ := by
  let φ' : Over.mk f ⟶ Over.mk b := Over.homMk φ.val φ.property
  let ψ' : Over.mk f ⟶ Over.mk b := Over.homMk ψ.val ψ.property
  let i : (equalizer φ' ψ').left ⟶ A := (equalizer.ι φ' ψ').left
  have : IsSeparated (Over.mk b).hom := inferInstanceAs (IsSeparated b)
  have : IsClosedImmersion i := isClosedImmersion_equalizer_ι_left φ' ψ'
  have hcond : i ≫ φ.val = i ≫ ψ.val :=
    congrArg (fun q : equalizer φ' ψ' ⟶ Over.mk b => q.left)
      (equalizer.condition φ' ψ')
  constructor
  · intro hx
    have hrange : Set.range x.val ⊆ Set.range i := by
      rintro _ ⟨p, rfl⟩
      rw [Subsingleton.elim p (IsLocalRing.closedPoint k)]
      exact hx
    obtain ⟨l, hl, _⟩ :=
      IsClosedImmersion.existsUnique_comp_eq_of_range_subset_of_isReduced i x.val hrange
    apply Subtype.ext
    change x.val ≫ φ.val = x.val ≫ ψ.val
    rw [← hl, Category.assoc, hcond, ← Category.assoc]
  · intro hx
    let x' : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f := Over.homMk x.val x.property
    have hx' : x' ≫ φ' = x' ≫ ψ' := by
      apply Over.OverMorphism.ext
      exact congrArg Subtype.val hx
    let l := equalizer.lift x' hx'
    have hl : l.left ≫ i = x.val :=
      congrArg (fun q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f => q.left)
        (equalizer.lift_ι x' hx')
    exact ⟨l.left (IsLocalRing.closedPoint k),
      congrArg (fun q : Spec (CommRingCat.of k) ⟶ A => q (IsLocalRing.closedPoint k)) hl⟩

/-- Actual homomorphisms from an abelian variety to a separated group are
determined by their values on all finite-order points in characteristic zero. -/
theorem hom_eq_of_agree_on_all_torsion
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {A B : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k))
    (b : B ⟶ Spec (CommRingCat.of k)) [IsProper f] [ConnectedSpace A] [IsSeparated b]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (M : RelativeGroupLaw k b) (g : ℕ) [SmoothOfRelativeDimension g f]
    (φ ψ : SchemeHomOver f b) (hφ : IsHom L M φ) (hψ : IsHom L M ψ)
    (htors : ∀ (n : ℕ), n ≠ 0 →
      ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
        L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of k))) n x →
          NeronModelInfra.schemeHomOverComp x φ = NeronModelInfra.schemeHomOverComp x ψ) :
    φ = ψ := by
  have : Smooth f := SmoothOfRelativeDimension.smooth g f
  have : IsIntegral A := isIntegral_of_smooth_of_preconnectedSpace f
  let φ' : Over.mk f ⟶ Over.mk b := Over.homMk φ.val φ.property
  let ψ' : Over.mk f ⟶ Over.mk b := Over.homMk ψ.val ψ.property
  let e : (equalizer φ' ψ').left ⟶ A := (equalizer.ι φ' ψ').left
  have : IsSeparated (Over.mk b).hom := inferInstanceAs (IsSeparated b)
  have : IsClosedImmersion e := isClosedImmersion_equalizer_ι_left φ' ψ'
  let Z : Set A := Set.range e
  have hZ : IsClosed Z := e.isClosedEmbedding.isClosed_range
  have hmem (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
      x.val (IsLocalRing.closedPoint k) ∈ Z ↔
        NeronModelInfra.schemeHomOverComp x φ = NeronModelInfra.schemeHomOverComp x ψ :=
    mem_range_relativeEqualizer_iff k φ ψ x
  have hone : (L.one (𝟙 (Spec (CommRingCat.of k)))).val
      (IsLocalRing.closedPoint k) ∈ Z := by
    rw [hmem, hφ.one, hψ.one]
  have hmul (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
      (hx : x.val (IsLocalRing.closedPoint k) ∈ Z)
      (hy : y.val (IsLocalRing.closedPoint k) ∈ Z) :
      (L.mul (𝟙 (Spec (CommRingCat.of k))) x y).val (IsLocalRing.closedPoint k) ∈ Z := by
    rw [hmem] at hx hy ⊢
    rw [hφ.mul, hψ.mul, hx, hy]
  obtain ⟨H, i, LH, hi, _, hrange, hhom⟩ :=
    exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem k f L Z hZ hone hmul
  have : IsClosedImmersion i := hi
  have hsurj : Set.range i = Set.univ :=
    range_eq_univ_of_contains_all_torsion k f L hc g i LH hhom fun n hn x hx => by
      rw [hrange, hmem]
      exact htors n hn x hx
  have heRange : Set.range e = Set.univ := hrange.symm.trans hsurj
  have : Surjective e := ⟨Set.range_eq_univ.mp heRange⟩
  have : IsIso e := isIso_of_isClosedImmersion_of_surjective e
  apply Subtype.ext
  apply (cancel_epi e).mp
  exact congrArg (fun q : equalizer φ' ψ' ⟶ Over.mk b => q.left)
    (equalizer.condition φ' ψ')

/-- An actual group endomorphism of an abelian variety is the identity when
it fixes every finite-order point. -/
theorem hom_eq_id_of_fixes_all_torsion
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k))
    [IsProper f] [ConnectedSpace A]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (φ : SchemeHomOver f f) (hφ : IsHom L L φ)
    (htors : ∀ (n : ℕ), n ≠ 0 →
      ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
        L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of k))) n x →
          NeronModelInfra.schemeHomOverComp x φ = x) :
    φ = NeronModelInfra.schemeHomOverId f := by
  apply hom_eq_of_agree_on_all_torsion k f f L hc L g φ
    (NeronModelInfra.schemeHomOverId f) hφ (IsHom.id L)
  intro n hn x hx
  rw [NeronModelInfra.schemeHomOverComp_id_right]
  exact htors n hn x hx

end GoodReductionJacobian.RelativeGroupLaw
