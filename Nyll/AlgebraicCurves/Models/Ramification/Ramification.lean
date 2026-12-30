/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.FunctionFields.FieldEquivSymmStalkMapEqAlgebraMap
public import Nyll.AlgebraicCurves.Models.Divisors.StalkModulusComparison
public import Nyll.AlgebraicCurves.Models.Divisors.CartierPointDecomposition
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Nyll.AlgebraicCurves.Places.Restriction.RestrictEqMem
import Nyll.AlgebraicCurves.Places.NormTrace.OrdNormEqSumFiberOverSeparable

/-! # Ramification in the fibre ideal of a closed point

On stalks the extension of a parameter generates a power of the maximal ideal.
Its order determines the exponent. Discreteness of the fibre ensures that every
stalk above the given closed point is counted in the product.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicCurve.Place

theorem map_maximalIdeal_eq_pow_of_local_map
    {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [Algebra.IsIntegral F L] (v : Place k F) (w : Place k L)
    {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B]
    (eA : A ≃+* v.toValuationSubring) (eB : B ≃+* w.toValuationSubring)
    (hcompat : ∀ a : A, ((eB (algebraMap A B a) : w.toValuationSubring) : L) =
      algebraMap F L ((eA a : v.toValuationSubring) : F)) :
    (IsLocalRing.maximalIdeal A).map (algebraMap A B) =
      IsLocalRing.maximalIdeal B ^ w.ramificationIndex F := by
  have hrestrict : w.restrict F = v := by
    apply v.restrict_eq_of_forall_mem w
    intro a ha
    let b : A := eA.symm ⟨a, ha⟩
    have hb : ((eA b : v.toValuationSubring) : F) = a :=
      congrArg Subtype.val (eA.apply_symm_apply ⟨a, ha⟩)
    rw [← hb, ← hcompat b]
    exact (eB (algebraMap A B b)).property
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  let a : A := eA.symm t
  let b : w.toValuationSubring := eB (algebraMap A B a)
  have hord : w.ord (b : L) = (w.ramificationIndex F : ℤ) := by
    rw [hcompat a, w.ord_restrict, hrestrict]
    dsimp only [a]
    rw [eA.apply_symm_apply, v.ord_coe_irreducible ht, mul_one]
  have nonzero : Ideal.span {b} ≠ ⊥ := by
    intro h
    rw [Ideal.span_singleton_eq_bot.mp h, ZeroMemClass.coe_zero, w.ord_zero] at hord
    exact (Nat.cast_ne_zero.mpr (w.ramificationIndex_pos (F := F)).ne') hord.symm
  obtain ⟨s, hs⟩ := IsDiscreteValuationRing.exists_irreducible w.toValuationSubring
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible nonzero hs
  rw [← Ideal.span_singleton_pow, ← hs.maximalIdeal_eq] at hn
  have exponent : n = w.ramificationIndex F := by
    exact_mod_cast (w.ord_coe_eq_of_span_singleton_eq_pow_maximalIdeal hn).symm.trans hord
  have source : IsLocalRing.maximalIdeal A = Ideal.span {a} := by
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal eA.symm,
      ht.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
    rfl
  rw [source, Ideal.map_span, Set.image_singleton, ← exponent]
  have inj : Function.Injective (Ideal.map (eB : B →+* w.toValuationSubring)) :=
    (Ideal.relIsoOfBijective (eB : B →+* w.toValuationSubring) eB.bijective).symm.injective
  apply inj
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_pow,
    IsLocalRing.map_ringEquiv_maximalIdeal]
  exact hn

end AlgebraicCurve.Place

namespace AlgebraicCurve.CurveModel

theorem map_stalkMap_maximalIdeal_eq_pow_ramificationIndex
    {k : Type u} [Field k] [IsAlgClosed k] {F F' : Type v} [Field F] [Field F'] [Algebra k F]
      [Algebra k F']
    [IsCurveOver k F] [IsCurveOver k F'] [Algebra.EssFiniteType k F] [Algebra.EssFiniteType k F']
    [Algebra F F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']
    (M : CurveModel k F) (M' : CurveModel k F')
    (π : M'.C ⟶ M.C) (hπ : π ≫ M.toBase = M'.toBase)
    [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (hplace : ∀ (y : {q : Spec (CommRingCat.of k) ⟶ M'.C // q ≫ M'.toBase = 𝟙 _})
        (x : {q : Spec (CommRingCat.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _}),
      y.val ≫ π = x.val → (M'.pointEquivPlace y).restrict F = M.pointEquivPlace x)
    (y : {q : Spec (CommRingCat.of k) ⟶ M'.C // q ≫ M'.toBase = 𝟙 _}) :
    (IsLocalRing.maximalIdeal (M.C.presheaf.stalk (π.base (pointEquivClosedPoint M'.toBase
      y).val))).map
        (π.stalkMap (pointEquivClosedPoint M'.toBase y).val).hom =
      IsLocalRing.maximalIdeal (M'.C.presheaf.stalk (pointEquivClosedPoint M'.toBase y).val) ^
        ((M'.pointEquivPlace y).ramificationIndex F) := by
  let z := pointEquivClosedPoint M'.toBase y
  let p : closedPoints M.C := ⟨π z.val, by
    change IsClosed {π z.val}
    simpa only [Set.image_singleton] using π.isClosedMap {z.val} z.property⟩
  let : Algebra (M.C.presheaf.stalk p.val) (M'.C.presheaf.stalk z.val) :=
    (π.stalkMap z.val).hom.toAlgebra
  exact Place.map_maximalIdeal_eq_pow_of_local_map (M.placeOfPoint p) (M'.placeOfPoint z)
    (M.stalkValuationEquiv p) (M'.stalkValuationEquiv z)
    (ffEquiv_symm_stalkMap_eq_algebraMap M M' π hπ hplace z.val)

theorem kernelStalk {k : Type u} [Field k] [IsAlgClosed k]
    {F : Type v} [Field F] [Algebra k F] (M : CurveModel k F)
    (x : {q : Spec (CommRingCat.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _}) :
    let p := pointEquivClosedPoint M.toBase x
    x.val.ker.stalkIdeal p.val = IsLocalRing.maximalIdeal (M.C.presheaf.stalk p.val) ∧
      ∀ z : M.C, z ≠ p.val → x.val.ker.stalkIdeal z = ⊤ := by
  intro p
  have eq : (pointOfClosedPoint M.toBase p.val p.property) = x.val :=
    congrArg Subtype.val ((pointEquivClosedPoint M.toBase).symm_apply_apply x)
  exact ⟨eq ▸ M.pointOfClosedPoint_ker_stalkIdeal p, fun z hz =>
    eq ▸ M.pointOfClosedPoint_ker_stalkIdeal_of_ne p z hz⟩

theorem ker_comap_eq_prod_ker_pow_ramificationIndex
    {k : Type u} [Field k] [IsAlgClosed k] {F F' : Type v} [Field F] [Field F'] [Algebra k F]
      [Algebra k F']
    [IsCurveOver k F] [IsCurveOver k F'] [Algebra.EssFiniteType k F] [Algebra.EssFiniteType k F']
    [Algebra F F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']
    (M : CurveModel k F) (M' : CurveModel k F')
    (π : M'.C ⟶ M.C) (hπ : π ≫ M.toBase = M'.toBase)
    [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (hplace : ∀ (y : {q : Spec (CommRingCat.of k) ⟶ M'.C // q ≫ M'.toBase = 𝟙 _})
        (x : {q : Spec (CommRingCat.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _}),
      y.val ≫ π = x.val → (M'.pointEquivPlace y).restrict F = M.pointEquivPlace x)
    (x : {q : Spec (CommRingCat.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _}) :
    (x.val.ker).comap π =
      ∏ w ∈ (M.pointEquivPlace x).fiber F', ((M'.pointEquivPlace.symm w).val.ker) ^
        (w.ramificationIndex F) := by
  classical
  apply Scheme.IdealSheafData.ext_of_stalkIdeal_eq
  intro z
  rw [Scheme.IdealSheafData.stalkIdeal_comap, Scheme.IdealSheafData.stalkIdeal_finset_prod]
  simp only [Scheme.IdealSheafData.stalkIdeal_pow]
  let p := pointEquivClosedPoint M.toBase x
  have project (w : Place k F') (hw : w ∈ (M.pointEquivPlace x).fiber F') :
      π (pointEquivClosedPoint M'.toBase (M'.pointEquivPlace.symm w)).val = p.val := by
    let y := M'.pointEquivPlace.symm w
    let a : {q : Spec (CommRingCat.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _} :=
      ⟨y.val ≫ π, by rw [Category.assoc, hπ, y.property]⟩
    have eq : a = x := M.pointEquivPlace.injective
      ((hplace y a rfl).symm.trans (by
        rw [show M'.pointEquivPlace y = w from M'.pointEquivPlace.apply_symm_apply w]
        exact Place.mem_fiber.mp hw))
    exact congrArg (fun b => (pointEquivClosedPoint M.toBase b).val) eq
  by_cases hz : π z = p.val
  · have closed : IsClosed ({z} : Set M'.C) := by
      have : DiscreteTopology (π ⁻¹' {p.val}) := (π.isDiscrete_preimage_singleton p.val).to_subtype
      have hc : IsClosed ({p.val} : Set M.C) := p.property
      simpa only [Set.image_singleton] using
        (hc.preimage π.continuous).isClosedMap_subtypeVal
          ({⟨z, hz⟩} : Set (π ⁻¹' {p.val})) isClosed_singleton
    obtain ⟨y, hy⟩ := (pointEquivClosedPoint M'.toBase).surjective ⟨z, closed⟩
    have eq : (pointEquivClosedPoint M'.toBase y).val = z := congrArg Subtype.val hy
    subst z
    let a : {q : Spec (CommRingCat.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _} :=
      ⟨y.val ≫ π, by rw [Category.assoc, hπ, y.property]⟩
    have ax : a = x := (pointEquivClosedPoint M.toBase).injective (Subtype.ext hz)
    subst x
    have here : a.val.ker.stalkIdeal (π (pointEquivClosedPoint M'.toBase y).val) =
        IsLocalRing.maximalIdeal (M.C.presheaf.stalk (π (pointEquivClosedPoint M'.toBase y).val)) :=
      (kernelStalk M a).1
    rw [here, map_stalkMap_maximalIdeal_eq_pow_ramificationIndex M M' π hπ hplace y]
    symm
    rw [Finset.prod_eq_single (M'.pointEquivPlace y)]
    · rw [M'.pointEquivPlace.symm_apply_apply, (kernelStalk M' y).1]
    · intro w _ ne
      have diff : (pointEquivClosedPoint M'.toBase y).val ≠
          (pointEquivClosedPoint M'.toBase (M'.pointEquivPlace.symm w)).val := by
        intro h
        have e := (pointEquivClosedPoint M'.toBase).injective (Subtype.ext h)
        exact ne (by rw [e, M'.pointEquivPlace.apply_symm_apply])
      rw [(kernelStalk M' (M'.pointEquivPlace.symm w)).2 _ diff, Ideal.top_pow, Ideal.one_eq_top]
    · exact fun h => (h (Place.mem_fiber.mpr (hplace y a rfl))).elim
  · rw [(kernelStalk M x).2 (π z) hz, Ideal.map_top, ← Ideal.one_eq_top]
    symm
    apply Finset.prod_eq_one
    intro w hw
    have diff : z ≠ (pointEquivClosedPoint M'.toBase (M'.pointEquivPlace.symm w)).val :=
      fun e => hz ((congrArg (fun b => π b) e).trans (project w hw))
    rw [(kernelStalk M' (M'.pointEquivPlace.symm w)).2 z diff, Ideal.top_pow, Ideal.one_eq_top]

end AlgebraicCurve.CurveModel
