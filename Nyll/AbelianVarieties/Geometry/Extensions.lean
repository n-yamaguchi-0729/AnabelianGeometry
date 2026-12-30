/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Sites.Pretopology
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Topology.Sober
public import Mathlib.Tactic.Set
public import Nyll.AbelianVarieties.NeronModels.Basic
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawExtension
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawIsGreatestOpensDifferenceExtension
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawOpensDiagonalDifferenceExtension
public import Nyll.SchemeTheory.LocalGeometry.DVRStalks
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.AlgebraicCurves.Geometry.Schemes.FunctionFields.RationalMapSpecializesKrullDimensionLeOne
public import Nyll.SchemeTheory.LocalGeometry.SmoothDVRStalk
public import Nyll.SchemeTheory.RingTheory.RegularLocal.CohenMacaulay
public import Nyll.SchemeTheory.RingTheory.RegularLocal.RegularLocalDomain
public import Nyll.SchemeTheory.RingTheory.RegularLocal.QuotientRegular

/-!
# Extending group-valued morphisms over a DVR

A diagonal difference extension descends to the full smooth source. Rational maps and
regular local stalks provide the maximal difference domain and its diagonal neighborhoods.
The underlying open-domain and Krull-dimension constructions reuse their existing owners.
-/

@[expose] public section

section

namespace GoodReductionJacobian.RelativeGroupLaw

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

theorem exists_extension_of_diagonal_difference_extension
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (hVs : ∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
        x.val ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f)
    (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)
    (hd : (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.val, by rw [Category.assoc, d.property]⟩
            ⟨c ≫ v.val, by
              rw [Category.assoc, v.property, ← Category.assoc, ← hc, Category.assoc,
                Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.val, by
            rw [Category.assoc, v.property, ← Category.assoc, ← hb, Category.assoc,
              Category.assoc]⟩)) :
    ∃ φ : SchemeHomOver t f, V.ι ≫ φ.val = v.val := by
  refine exists_extension_of_diagonal_difference_extension_of_fibrewise_generalization
    R G t V ?_ v W d hd
  intro x
  by_cases h : t x = IsLocalRing.closedPoint R
  · let S := {y : T // t y = IsLocalRing.closedPoint R}
    have : QuasiSober S :=
      ((IsLocalRing.isClosed_singleton_closedPoint R).preimage
        t.continuous).isClosedEmbedding_subtypeVal.quasiSober
    let a : S := ⟨x, h⟩
    have ir : IsIrreducible (irreducibleComponent a) := isIrreducible_irreducibleComponent
    obtain ⟨y, hy⟩ := QuasiSober.sober ir isClosed_irreducibleComponent
    refine ⟨y.val, ?_, y.property.trans h.symm,
      (hy.specializes mem_irreducibleComponent).map continuous_subtypeVal⟩
    exact (hy.mem_open_set_iff (V.isOpen.preimage continuous_subtypeVal)).mpr
      (hVs _ (irreducibleComponent_mem_irreducibleComponents a))
  · exact ⟨x, hVη x h, rfl, specializes_rfl⟩

end GoodReductionJacobian.RelativeGroupLaw
end

section
namespace GoodReductionJacobian.RelativeGroupLaw

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

private theorem dense_generic_open {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) [Smooth t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V) :
    Dense (V : Set T) := by
  have h : Dense ({⊥} : Set (PrimeSpectrum R)) :=
    fun x ↦ specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes _ x).mp bot_le)
  apply (h.preimage t.isOpenMap).mono
  intro x hx
  refine hVη x fun e ↦ IsDiscreteValuationRing.not_a_field R ?_
  exact congrArg PrimeSpectrum.asIdeal (e.symm.trans hx)

theorem exists_isGreatest_opens_difference_extension
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (_hVs : ∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
        x.val ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ p : ↑(pullback t t), (pullback.fst t t).base p ∈ V → (pullback.snd t t).base p ∈ V →
          p ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.val, by rw [Category.assoc, d.property]⟩
            ⟨c ≫ v.val, by
              rw [Category.assoc, v.property, ← Category.assoc, ← hc, Category.assoc,
                Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.val, by
            rw [Category.assoc, v.property, ← Category.assoc, ← hb, Category.assoc,
              Category.assoc]⟩) ∧
      (∀ (W' : (pullback t t).Opens) (d' : SchemeHomOver (W'.ι ≫ pullback.fst t t ≫ t) f)
        (W₀ : (pullback t t).Opens) (h₀ : W₀ ≤ W ⊓ W'),
        ((W' : Set ↑(pullback t t)) ⊆ closure (W₀ : Set ↑(pullback t t))) →
        (pullback t t).homOfLE (h₀.trans inf_le_left) ≫ d.val = (pullback t t).homOfLE
            (h₀.trans inf_le_right) ≫ d'.val →
        W' ≤ W ∧ ∀ (S : Scheme.{u}) (a' : S ⟶ ↑W') (a : S ⟶ ↑W), a' ≫ W'.ι = a ≫ W.ι →
            a' ≫ d'.val = a ≫ d.val) :=
  G.exists_isGreatest_opens_difference_extension_over_base R t V (dense_generic_open t V hVη) v

end GoodReductionJacobian.RelativeGroupLaw
end

section
namespace GoodReductionJacobian.RelativeGroupLaw

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

theorem exists_opens_diagonal_difference_extension
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) [Smooth f]
        [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (hVs : ∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
        x.val ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.val, by rw [Category.assoc, d.property]⟩
            ⟨c ≫ v.val, by
              rw [Category.assoc, v.property, ← Category.assoc, ← hc, Category.assoc,
                Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.val, by
            rw [Category.assoc, v.property, ← Category.assoc, ← hb, Category.assoc,
              Category.assoc]⟩) :=
  G.exists_opens_diagonal_difference_extension_regular R t V
    (mem_of_ringKrullDim_stalk_le_one_of_isDiscreteValuationRing R t V hVη hVs) v

end GoodReductionJacobian.RelativeGroupLaw
end
