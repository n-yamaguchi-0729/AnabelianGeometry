/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Finite

public import Nyll.SchemeTheory.Descent.FiniteQuotients
public import StacksFrontier.AlgebraicGeometry.Descent.FiniteFpqcLocalAtTarget

/-! # Finiteness of a quotient from its kernel pair

The first projection of a kernel pair is a base change of the quotient
map. Check its finiteness on an invariant cover and descend by fpqc
locality of finite locally free morphisms (Stacks, Tag 02VO).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Stacks.Morphisms

namespace AlgebraicGeometry.Scheme

universe u

/-- A flat, finitely presented fpqc quotient of a finite relation is finite. -/
theorem finite_of_fppf_kernelPair {X R Y : Scheme.{u}} {s t : R ⟶ X} {p : X ⟶ Y}
    [QuasiCompact p] [Flat p] [LocallyOfFinitePresentation p] [Surjective p]
    (pair : IsPullback s t p p) (finite : IsFinite s) : IsFinite p := by
  have fs : IsFiniteLocallyFree s :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation s).mpr
      ⟨finite, MorphismProperty.of_isPullback (P := @Flat) pair.flip inferInstance,
        MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) pair.flip inferInstance⟩
  have cover : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) p :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have := isFiniteLocallyFree_descendsAlong.{u}
  have fp := MorphismProperty.of_isPullback_of_descendsAlong
    (P := (@IsFiniteLocallyFree : MorphismProperty Scheme.{u})) pair cover fs
  exact ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation p).mp fp).1

theorem exists_quotient_of_forall_exists_quotient_restrict
    {X R : Scheme.{u}} (s t : R ⟶ X)
    (W : X → X.Opens) (hxW : ∀ x, x ∈ W x) (hinv : ∀ x, s ⁻¹ᵁ W x = t ⁻¹ᵁ W x)
    (loc : ∀ x, ∃ (Y : Scheme.{u}) (p : (W x).toScheme ⟶ Y),
      (s ∣_ W x) ≫ p = ((R.isoOfEq (hinv x)).hom ≫ (t ∣_ W x)) ≫ p ∧
      IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      IsPullback (s ∣_ W x) ((R.isoOfEq (hinv x)).hom ≫ (t ∣_ W x)) p p) :
    ∃ (Y : Scheme.{u}) (p : X ⟶ Y) (w : s ≫ p = t ≫ p),
      IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      IsPullback s t p p ∧ Nonempty (IsColimit (Cofork.ofπ p w)) := by
  have localData : ∀ x, ∃ (Y : Scheme.{u}) (p : (W x).toScheme ⟶ Y),
      (s ∣_ W x) ≫ p = ((R.isoOfEq (hinv x)).hom ≫ (t ∣_ W x)) ≫ p ∧
      Flat p ∧ LocallyOfFinitePresentation p ∧ QuasiCompact p ∧ Surjective p ∧
      IsPullback (s ∣_ W x) ((R.isoOfEq (hinv x)).hom ≫ (t ∣_ W x)) p p := by
    intro x
    obtain ⟨Y, p, e, hf, h₁, h₂, h₃, H⟩ := loc x
    exact ⟨Y, p, e, h₁, h₂, inferInstance, h₃, H⟩
  obtain ⟨Y, p, e, flat, lfp, qc, surj, pair, coeq⟩ :=
    exists_fppf_quotient_of_forall_exists_quotient_restrict s t W hxW hinv localData
  refine ⟨Y, p, e, finite_of_fppf_kernelPair pair ?_, flat, lfp, surj, pair, coeq⟩
  have : IsZariskiLocalAtTarget (@IsFinite : MorphismProperty Scheme.{u}) :=
    isZariskiLocalAtTarget_isFinite
  have covered : ⨆ x, W x = ⊤ := top_unique fun x _ => (le_iSup W x) (hxW x)
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite) W covered
  intro x
  obtain ⟨_, _, _, finite, _, _, _, square⟩ := loc x
  exact MorphismProperty.of_isPullback (P := @IsFinite) square.flip finite

end AlgebraicGeometry.Scheme
