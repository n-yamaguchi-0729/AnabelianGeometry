/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.SpreadingOut
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Smooth.Locus
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect
public import Nyll.SchemeTheory.RingTheory.Ramification.UnramifiedDVR
public import Nyll.SchemeTheory.LocalGeometry.DVRStalks
public import Nyll.SchemeTheory.LocalGeometry.SmoothDVRStalk
import Nyll.SchemeTheory.Morphisms.OpenFlatLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.ResidueFieldOpenImmersion

/-!
# Local sections and open immersions

Spread out a local lift by working over the domain of definition of the
original map. For a smooth birational stalk, faithful flatness identifies
the local rings, so Stacks supplies an open immersion near the point.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Spread the germ of a lift as a local section of the pullback over the original scheme. -/
theorem exists_opens_comp_eq_base_eq_of_isLocalHom
    {X Y Y' : Scheme.{u}} (U : X.Opens) (α : (U : Scheme.{u}) ⟶ Y) (z : X) (hzU : z ∈ U)
    [X.IsGermInjectiveAt z]
    (β : Y' ⟶ Y) [LocallyOfFiniteType β]
    {O : Type u} [CommRing O] [IsLocalRing O]
    (ℓ₀ : Spec (CommRingCat.of O) ⟶ Y) (ℓ : Spec (CommRingCat.of O) ⟶ Y') (hℓ : ℓ ≫ β = ℓ₀)
    (φ : CommRingCat.of O ⟶ X.presheaf.stalk z) [IsLocalHom φ.hom]
    (hφ : Spec.map φ ≫ ℓ₀ = U.fromSpecStalkOfMem z hzU ≫ α) :
    ∃ (U' : X.Opens) (hU' : U' ≤ U) (hzU' : z ∈ U') (α' : (U' : Scheme.{u}) ⟶ Y'),
      α' ≫ β = X.homOfLE hU' ≫ α ∧ α'.base ⟨z, hzU'⟩ = ℓ.base (IsLocalRing.closedPoint O) := by
  let a := U.fromSpecStalkOfMem z hzU
  let b := Spec.map φ ≫ ℓ
  have comm : a ≫ α = b ≫ β := by
    dsimp only [a, b]
    rw [Category.assoc, hℓ, hφ]
  let p := pullback.fst α β
  let r := pullback.snd α β
  let w := pullback.lift a b comm
  have hw : w ≫ p ≫ U.ι = X.fromSpecStalk z ≫ 𝟙 X := by
    rw [← Category.assoc, show w ≫ p = a from pullback.lift_fst _ _ _, Category.comp_id]
    exact U.fromSpecStalkOfMem_ι z hzU
  obtain ⟨V, hz, u, hu, section_eq⟩ :=
    spread_out_of_isGermInjective' (𝟙 X) (p ≫ U.ι) w hw
  have proj : (u ≫ p) ≫ U.ι = V.ι := by rw [Category.assoc, section_eq, Category.comp_id]
  have sub : V ≤ U := by
    intro y hy
    have h : U.ι ((u ≫ p) ⟨y, hy⟩) = y := congrArg (fun m : V.toScheme ⟶ X => m ⟨y, hy⟩) proj
    have mem : U.ι ((u ≫ p) ⟨y, hy⟩) ∈ U := ((u ≫ p) ⟨y, hy⟩).property
    rwa [h] at mem
  have factor : u ≫ p = X.homOfLE sub := (cancel_mono U.ι).mp
    (proj.trans (X.homOfLE_ι sub).symm)
  refine ⟨V, sub, hz, u ≫ r, ?_, ?_⟩
  · rw [← factor, Category.assoc, Category.assoc, show r ≫ β = p ≫ α from pullback.condition.symm]
  · let c := IsLocalRing.closedPoint (X.presheaf.stalk z)
    have hc : V.fromSpecStalkOfMem z hz c = (⟨z, hz⟩ : V.toScheme) := by
      apply V.ι.isOpenEmbedding.injective
      erw [← Scheme.Hom.comp_apply, Scheme.Opens.fromSpecStalkOfMem_ι]
      exact Scheme.fromSpecStalk_closedPoint
    have wb : V.fromSpecStalkOfMem z hz ≫ u ≫ r = Spec.map φ ≫ ℓ := by
      rw [← Category.assoc, ← hu]
      exact pullback.lift_snd _ _ _
    change (u ≫ r) (⟨z, hz⟩ : V.toScheme) = ℓ _
    erw [← hc, ← Scheme.Hom.comp_apply, wb, Scheme.Hom.comp_apply]
    exact congrArg ℓ (IsLocalRing.comap_closedPoint φ.hom)

/-- An open section with the full inverse image as its range is itself a pullback. -/
theorem isIso_morphismRestrict_of_isOpenImmersion_of_range_eq
    {P P' : Scheme.{u}} (β : P' ⟶ P) (U : P.Opens) (s : (U : Scheme.{u}) ⟶ P') [IsOpenImmersion s]
    (hsβ : s ≫ β = U.ι) (hsr : Set.range s.base = β.base ⁻¹' (U : Set P)) :
    IsIso (β ∣_ U) := by
  have square : IsPullback (𝟙 U.toScheme) s U.ι β := by
    apply IsOpenImmersion.isPullback _ _ _ _ (hsβ.trans (Category.id_comp U.ι).symm)
    rw [Scheme.Opens.opensRange_ι]
    exact TopologicalSpace.Opens.ext hsr.symm
  rw [← (isPullback_morphismRestrict β U).isoIsPullback_hom_fst _ _ square]
  infer_instance

private theorem open_of_smooth_fraction_stalk
    {U W : Scheme.{u}} (v : U ⟶ W) [LocallyOfFiniteType v] [IsLocallyNoetherian W]
    (x : U) [IsDomain (U.presheaf.stalk x)]
    (frac : let : Algebra (W.presheaf.stalk (v x)) (FractionRing (U.presheaf.stalk x)) :=
        ((algebraMap (U.presheaf.stalk x) (FractionRing (U.presheaf.stalk x))).comp
          (v.stalkMap x).hom).toAlgebra
      IsFractionRing (W.presheaf.stalk (v x)) (FractionRing (U.presheaf.stalk x)))
    (smooth : (v.stalkMap x).hom.FormallySmooth) :
    ∃ V : U.Opens, x ∈ V ∧ IsOpenImmersion (V.ι ≫ v) := by
  have : Smooth (v.smoothLocus.ι ≫ v) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq,
      Scheme.Opens.ι_preimage_self]
  have flat := (exists_flat_open_iff_flat_stalkMap v x).mp
    ⟨v.smoothLocus, Scheme.Hom.mem_smoothLocus.mpr smooth, inferInstance⟩
  let A := W.presheaf.stalk (v x)
  let B := U.presheaf.stalk x
  let K := FractionRing B
  let : Algebra A B := (v.stalkMap x).hom.toAlgebra
  let : Algebra A K := ((algebraMap B K).comp (v.stalkMap x).hom).toAlgebra
  have tower := IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := K) fun _ => rfl
  have : IsFractionRing A K := frac
  have : Module.Flat A B := flat
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (v.stalkMap x).hom)
  apply exists_isOpenImmersion_of_isIso_stalkMap v x
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (IsLocalRing.bijective_algebraMap_of_flat_of_isLocalHom_of_isFractionRing
      (A := A) (B := B) (F := K))

/-- The DVR case follows from the more general smooth fraction-field criterion. -/
theorem exists_isOpenImmersion_of_formallySmooth_stalk_of_isFractionRing_of_isDiscreteValuationRing
    {U W : Scheme.{u}} (v : U ⟶ W) [LocallyOfFiniteType v] [IsLocallyNoetherian W]
    (x : U) [IsDomain (U.presheaf.stalk x)] [IsDiscreteValuationRing (U.presheaf.stalk x)]
    (π : W.presheaf.stalk (v.base x)) (_hπ0 : π ≠ 0) (_hπ : (Ideal.span {π}).IsPrime)
    (hfrac : let : Algebra (W.presheaf.stalk (v.base x)) (FractionRing (U.presheaf.stalk x)) :=
        ((algebraMap (U.presheaf.stalk x) (FractionRing (U.presheaf.stalk x))).comp (v.stalkMap
          x).hom).toAlgebra
      IsFractionRing (W.presheaf.stalk (v.base x)) (FractionRing (U.presheaf.stalk x)))
    (hfs : let : Algebra (W.presheaf.stalk (v.base x)) (U.presheaf.stalk x) := (v.stalkMap
      x).hom.toAlgebra
      Algebra.FormallySmooth (W.presheaf.stalk (v.base x)) (U.presheaf.stalk x)) :
    ∃ V : U.Opens, x ∈ V ∧ IsOpenImmersion (V.ι ≫ v) := by
  exact open_of_smooth_fraction_stalk v x hfrac hfs

/-- Lift the prescribed generization along the flat projection from the open chart.
Maximality in the special fibre forces the lift to be the original point. -/
theorem Smooth.snd_apply_eq_and_exists_isOpenImmersion_homOfLE_comp_of_formallySmooth_stalk
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Z X Y : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) (f : X ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ Spec (CommRingCat.of R)) [Smooth z] [Smooth f] [Smooth g] [LocallyOfFiniteType g]
    (η : ↑(pullback z f)) (_hη : (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R)
    (hmax : ∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint
      R → y = η)
    (yT : ↑Y) (hyT : g.base yT = IsLocalRing.closedPoint R)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z g) (hv₁ : v ≫ pullback.fst z g = U₀.ι ≫ pullback.fst z f)
    (hgen : yT ⤳ (v ≫ pullback.snd z g).base ⟨η, hηU⟩)
    (hdom : IsDomain ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))
    (_hdom' : IsDomain ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)))
    (hfrac : let : Algebra ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ :
      Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :=
        ((algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) (FractionRing ((U₀ :
          Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))).comp (v.stalkMap ⟨η, hηU⟩).hom).toAlgebra
      IsFractionRing ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ :
        Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)))
    (hfs : let : Algebra ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ :
      Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) := (v.stalkMap ⟨η, hηU⟩).hom.toAlgebra
      Algebra.FormallySmooth ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ :
        Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :
    (v ≫ pullback.snd z g).base ⟨η, hηU⟩ = yT ∧
      ∃ (U₁ : (pullback z f).Opens) (_ : η ∈ U₁) (h₁ : U₁ ≤ U₀),
        IsOpenImmersion ((pullback z f).homOfLE h₁ ≫ v) := by
  let x : U₀.toScheme := ⟨η, hηU⟩
  have : IsDomain (U₀.toScheme.presheaf.stalk x) := hdom
  have overZ : v ≫ pullback.fst z g ≫ z = U₀.ι ≫ pullback.fst z f ≫ z := by
    rw [← Category.assoc, hv₁, Category.assoc]
  have : LocallyOfFiniteType (v ≫ pullback.fst z g ≫ z) := by
    rw [overZ]
    infer_instance
  have : LocallyOfFiniteType v := locallyOfFiniteType_of_comp v (pullback.fst z g ≫ z)
  have : IsLocallyNoetherian (pullback z g) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst z g ≫ z)
  obtain ⟨V, hx, hv⟩ := open_of_smooth_fraction_stalk v x hfrac hfs
  constructor
  · let a := V.ι ≫ U₀.ι
    let b := (V.ι ≫ v) ≫ pullback.snd z g
    let t : V.toScheme := ⟨x, hx⟩
    have square : a ≫ pullback.fst z f ≫ z = b ≫ g := by
      dsimp only [a, b]
      rw [Category.assoc, ← overZ, pullback.condition (f := z) (g := g), Category.assoc,
        Category.assoc]
    have gen : yT ⤳ b t := hgen
    obtain ⟨w, hw, image⟩ := Flat.generalizingMap b gen
    have hwclosed : (pullback.fst z f ≫ z) (a w) = IsLocalRing.closedPoint R := by
      rw [← Scheme.Hom.comp_apply, square, Scheme.Hom.comp_apply, image, hyT]
    have same : w = t := a.isOpenEmbedding.injective
      (hmax (a w) (hw.map a.continuous) hwclosed)
    exact (congrArg b same.symm).trans image
  · refine ⟨U₀.ι ''ᵁ V, ⟨x, hx, rfl⟩, U₀.ι_image_le V, ?_⟩
    have eq : (pullback z f).homOfLE (U₀.ι_image_le V) = (U₀.ι.isoImage V).inv ≫ V.ι := by
      rw [← cancel_mono U₀.ι, Scheme.homOfLE_ι, Category.assoc, Scheme.Hom.isoImage_inv_ι]
    rw [eq, Category.assoc]
    infer_instance

end AlgebraicGeometry
