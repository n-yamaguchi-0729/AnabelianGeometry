/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.ReducedBoundaryOpenChart
public import Nyll.SchemeTheory.Normalization.GenericFiber.GenericExtension
public import Mathlib.RingTheory.Localization.BaseChange

/-! # The literal localization of the chart over the complement of a section -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace EtaleFundamentalGroups.Kummer

universe u

private theorem isPullback_spec_away
    {R N : Type u} [CommRing R] [CommRing N] [Algebra R N] (a : R) :
    let d := algebraMap R N a
    IsPullback (Spec.map (CommRingCat.ofHom (Localization.awayMap (algebraMap R N) a)))
      (Spec.map (CommRingCat.ofHom (algebraMap N (Localization.Away d))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a))))
      (Spec.map (CommRingCat.ofHom (algebraMap R N))) := by
  intro d
  let A := Localization.Away a
  let C := Localization.Away d
  let f := Localization.awayMap (algebraMap R N) a
  let : Algebra A C := f.toAlgebra
  let : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R C r = f (algebraMap R A r)
    rw [IsScalarTower.algebraMap_apply R N C]
    change _ = IsLocalization.Away.map _ _ (algebraMap R N) a _
    rw [IsLocalization.Away.map, IsLocalization.map_eq]
  let : IsLocalization (Algebra.algebraMapSubmonoid N (Submonoid.powers a)) C := by
    change IsLocalization ((Submonoid.powers a).map (algebraMap R N)) C
    rw [Submonoid.map_powers]
    exact Localization.isLocalization
  let : Algebra.IsPushout R N A C := Algebra.isPushout_of_isLocalization
    (Submonoid.powers a) A N C
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout R N A C)).flip

private theorem range_fromSpec_away_subset_complement
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens) (hU : IsAffineOpen U)
    (a : Γ(X, U)) (ha : I.ideal ⟨U, hU⟩ = Ideal.span {a})
    (O : X.Opens) (hO : (O : Set X) = (I.support : Set X)ᶜ) :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (Localization.Away a))) ≫
      hU.fromSpec) ⊆ Set.range O.ι := by
  let R := Γ(X, U)
  let Z := Spec R
  let hTop : (I.comap hU.fromSpec).ideal ⟨⊤, isAffineOpen_top Z⟩ =
      (Ideal.span {a}).map (Scheme.ΓSpecIso R).inv.hom := by
    rw [ideal_comap_fromSpec_top I U hU, ha]
  let v : Spec (.of (Localization.Away a)) ⟶ Z :=
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a)))
  rw [Scheme.Opens.range_ι, hO]
  rintro _ ⟨x, rfl⟩
  change hU.fromSpec (v x) ∉ I.support
  intro hx
  have hs : v x ∈ (I.comap hU.fromSpec).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hx
  have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem
    (I := I.comap hU.fromSpec) (U := ⟨⊤, isAffineOpen_top Z⟩) (by trivial)).mp hs
  rw [hTop, Spec_zeroLocus] at hz
  have hm : a ∈ (v x).asIdeal := hz
    (Ideal.mem_map_of_mem (Scheme.ΓSpecIso R).inv.hom (Ideal.subset_span (Set.mem_singleton a)))
  change algebraMap R (Localization.Away a) a ∈ x.asIdeal at hm
  exact x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem hm
    (IsLocalization.Away.algebraMap_isUnit a))

/-- The original normalization being étale over the complement gives the
literal étale ring map on the principal open of the affine chart. -/
theorem etale_awayMap_of_genericNormalization_complement
    (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
    (I : X.IdealSheafData) (O : X.Opens) (hO : (O : Set X) = (I.support : Set X)ᶜ)
    (hAway : Etale (pullback.fst O.ι (X.genericExtensionMorphism L).fromNormalization))
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (a : Γ(X, U)) (ha : I.ideal ⟨U, hU⟩ = Ideal.span {a}) :
    let R := Γ(X, U)
    let : Algebra R L := X.affineExtensionAlgebra U L
    let N := integralClosure R L
    (Localization.awayMap (algebraMap R N) a).Etale := by
  intro R hRL N
  let C := Localization.Away (algebraMap R N a)
  let n := (X.genericExtensionMorphism L).fromNormalization
  let e := genericNormalizationChart X L U hU
  let w := Spec.map (CommRingCat.ofHom (algebraMap N C))
  let t := Spec.map (CommRingCat.ofHom (Localization.awayMap (algebraMap R N) a))
  let j := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a)))
  let b := IsOpenImmersion.lift O.ι (j ≫ hU.fromSpec)
    (range_fromSpec_away_subset_complement I U hU a ha O hO)
  have hb : b ≫ O.ι = j ≫ hU.fromSpec := IsOpenImmersion.lift_fac _ _ _
  have hFull : IsPullback t (w ≫ e) (b ≫ O.ι) n := by
    rw [hb]
    exact (isPullback_spec_away a).paste_vert (isPullback_genericNormalizationChart X L U hU)
  let c := pullback.lift (t ≫ b) (w ≫ e) (Category.assoc t b O.ι |>.trans hFull.w)
  have hf : c ≫ pullback.fst O.ι n = t ≫ b := pullback.lift_fst _ _ _
  have hs : c ≫ pullback.snd O.ι n = w ≫ e := pullback.lift_snd _ _ _
  have hc : IsPullback t c b (pullback.fst O.ι n) :=
    IsPullback.of_bot (by simpa only [hs] using hFull) hf.symm
      (IsPullback.of_hasPullback O.ι n)
  have ht : Etale t := MorphismProperty.of_isPullback (P := @Etale) hc.flip hAway
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp ht

end EtaleFundamentalGroups.Kummer
