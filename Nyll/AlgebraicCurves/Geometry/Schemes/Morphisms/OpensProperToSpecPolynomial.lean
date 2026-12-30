/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.AppLECongr

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Tactic.Ext
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-! # Proper coordinates with poles on the boundary

A boundary point is excluded as the centre of a test valuation as soon
as a nonunit there is reciprocal to the coordinate at every generalization
in the chart. The criterion works over any affine base. Valuation stalks
supply such a reciprocal on the maximal domain of a rational function.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Polynomial IsLocalRing

namespace AlgebraicGeometry.Scheme.Opens

variable {k : Type u} [CommRing k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))
  (U : C.Opens) (s : Γ(C, U))

/-- Map to the affine line defined by the section s. -/
abbrev coordinate : U.toScheme ⟶ Spec (.of k[X]) :=
  U.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (eval₂RingHom (U.ι ≫ c).affineCoefficients.hom (U.topIso.inv s)))

theorem coordinate_over (U : C.Opens) (s : Γ(C, U)) :
    ((U : Scheme.{u}).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (eval₂RingHom (U.ι ≫ c).affineCoefficients.hom (U.topIso.inv s)))) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X])) = U.ι ≫ c := by
  erw [Category.assoc, ← Spec.map_comp]
  refine Eq.trans ?_ (U.ι ≫ c).toSpecΓ_affineCoefficients
  apply congrArg (fun a : CommRingCat.of k ⟶ Γ(↑U, ⊤) => U.toScheme.toSpecΓ ≫ Spec.map a)
  apply CommRingCat.hom_ext
  exact RingHom.ext fun r => eval₂_C (a := r) (U.ι ≫ c).affineCoefficients.hom (U.topIso.inv s)

/-- At every boundary point the coordinate admits a nonunit reciprocal. -/
def BoundaryPoles : Prop :=
  ∀ x : C, x ∉ U → ∃ a : C.presheaf.stalk x, ¬ IsUnit a ∧
    ∀ (y : C) (hy : y ∈ U) (h : y ⤳ x),
      C.presheaf.stalkSpecializes h a * C.presheaf.germ U y hy s = 1

section

variable {R K : Type u} [CommRing R] [IsLocalRing R] [Field K]
  (α : R →+* K) (a : Spec (.of K) ⟶ U.toScheme)

omit [IsLocalRing R] in
private theorem at_test_point (b : Spec (.of R) ⟶ Spec (.of k[X]))
    (w : a ≫ coordinate c U s = Spec.map (CommRingCat.ofHom α) ≫ b) :
    (stalkClosedPointTo (a ≫ U.ι)).hom
      (C.presheaf.germ U _ (a (closedPoint K)).property s) ∈ α.range := by
  obtain ⟨β, rfl⟩ := Spec.map_surjective b
  let e := CommRingCat.ofHom
    (eval₂RingHom (U.ι ≫ c).affineCoefficients.hom (U.topIso.inv s))
  have square : e ≫ a.appTop ≫ (ΓSpecIso (.of K)).hom = β ≫ CommRingCat.ofHom α := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, SpecMap_ΓSpecIso_hom,
      ← Scheme.toSpecΓ_naturality, Category.assoc, Spec.map_comp]
    exact w
  have via : C.presheaf.germ U ((a ≫ U.ι) (closedPoint K)) (a (closedPoint K)).property ≫
      stalkClosedPointTo (a ≫ U.ι) =
      U.topIso.inv ≫ a.appTop ≫ (ΓSpecIso (.of K)).hom := by
    have eq : C.presheaf.germ U ((a ≫ U.ι) (closedPoint K)) (a (closedPoint K)).property ≫
        stalkClosedPointTo (a ≫ U.ι) =
        (a ≫ U.ι).appLE U ⊤ (preimage_eq_top_of_closedPoint_mem (a ≫ U.ι)
          (a (closedPoint K)).property).ge ≫ (ΓSpecIso (.of K)).hom := by
      erw [germ_stalkClosedPointTo, Scheme.Hom.appLE, Category.assoc]
    have i : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      rfl
    rw [eq, ← i, ← Category.assoc, ← Scheme.Hom.appLE_top_eq_appTop a,
      Scheme.Hom.appLE_comp_appLE]
  refine ⟨β.hom X, ?_⟩
  have xeq : e.hom X = U.topIso.inv s := eval₂_X _ _
  exact (congrArg (fun d : CommRingCat.of k[X] ⟶ CommRingCat.of K => d.hom X)
    square.symm).trans ((congrArg (a.appTop ≫ (ΓSpecIso (.of K)).hom).hom xeq).trans
      (congrArg (fun d : Γ(C, U) ⟶ CommRingCat.of K => d.hom s) via.symm))

private theorem centre_mem (poles : BoundaryPoles U s)
    (inj : Function.Injective α) (l : Spec (.of R) ⟶ C)
    (lift : Spec.map (CommRingCat.ofHom α) ≫ l = a ≫ U.ι)
    (reg : (stalkClosedPointTo (a ≫ U.ι)).hom
      (C.presheaf.germ U _ (a (closedPoint K)).property s) ∈ α.range) :
    l (closedPoint R) ∈ U := by
  by_contra miss
  obtain ⟨t, nonunit, reciprocal⟩ := poles _ miss
  let j := Spec.map (CommRingCat.ofHom α)
  have h : (a ≫ U.ι) (closedPoint K) ⤳ l (closedPoint R) := by
    rw [← lift]
    exact (specializes_closedPoint (j (closedPoint K))).map l.continuous
  have square : stalkClosedPointTo l ≫ CommRingCat.ofHom α =
      C.presheaf.stalkSpecializes h ≫ stalkClosedPointTo (a ≫ U.ι) := by
    apply Spec.map_injective
    apply (cancel_mono (C.fromSpecStalk (l (closedPoint R)))).mp
    simp only [Spec.map_comp, Category.assoc,
      SpecMap_stalkSpecializes_fromSpecStalk]
    erw [Spec_stalkClosedPointTo_fromSpecStalk l, Spec_stalkClosedPointTo_fromSpecStalk (a ≫ U.ι)]
    exact lift
  obtain ⟨r, hr⟩ := reg
  apply nonunit
  apply isUnit_of_map_unit (stalkClosedPointTo l).hom t
  refine isUnit_iff_exists_inv.mpr ⟨r, inj ?_⟩
  have eq : α ((stalkClosedPointTo l).hom t) =
      (stalkClosedPointTo (a ≫ U.ι)).hom (C.presheaf.stalkSpecializes h t) :=
    congrArg (fun d : C.presheaf.stalk (l (closedPoint R)) ⟶ CommRingCat.of K => d.hom t)
      square
  erw [map_mul, hr, eq, ← map_mul, reciprocal _ (a (closedPoint K)).property h, map_one, map_one]

omit [IsLocalRing R] in
private theorem test_ext (inj : Function.Injective α) {T : CommRingCat.{u}}
    {f g : Spec (.of R) ⟶ Spec T}
    (eq : Spec.map (CommRingCat.ofHom α) ≫ f = Spec.map (CommRingCat.ofHom α) ≫ g) :
    f = g := by
  obtain ⟨v, rfl⟩ := Spec.map_surjective f
  obtain ⟨w, rfl⟩ := Spec.map_surjective g
  rw [← Spec.map_comp, ← Spec.map_comp] at eq
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun t =>
    inj (congrArg (fun d : T ⟶ CommRingCat.of K => d.hom t) (Spec.map_injective eq))))

end

theorem proper_coordinate [IsProper c] [CompactSpace U.toScheme] (poles : BoundaryPoles U s) :
    IsProper (coordinate c U s) := by
  let π := Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X]))
  have baseEq : coordinate c U s ≫ π = U.ι ≫ c := coordinate_over c U s
  have : LocallyOfFiniteType (coordinate c U s ≫ π) := by
    rw [baseEq]
    infer_instance
  have : IsSeparated (coordinate c U s ≫ π) := by
    rw [baseEq]
    infer_instance
  have finiteType := locallyOfFiniteType_of_comp (coordinate c U s) π
  have separated := IsSeparated.of_comp (coordinate c U s) π
  refine IsProper.of_valuativeCriterion _ (ValuativeCriterion.iff.mpr
    ⟨?_, IsSeparated.valuativeCriterion _⟩)
  rintro ⟨R, K, a, b, ⟨w⟩⟩
  let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have square : (a ≫ U.ι) ≫ c = j ≫ b ≫ π := by
    rw [Category.assoc, ← baseEq, ← Category.assoc, w, Category.assoc]
  have extc : ValuativeCriterion.Existence c := by
    have hc : IsProper c := inferInstance
    rw [IsProper.eq_valuativeCriterion] at hc
    exact hc.1.1.1.existence
  obtain ⟨l, e, _⟩ := (extc ⟨R, K, a ≫ U.ι, b ≫ π, ⟨square⟩⟩).exists_lift
  have inj := IsFractionRing.injective R K
  have mem := centre_mem U s (algebraMap R K) a poles inj l e
    (at_test_point c U s (algebraMap R K) a b w)
  have sub : Set.range l ⊆ Set.range U.ι := by
    rw [range_ι]
    rintro _ ⟨x, rfl⟩
    exact (preimage_eq_top_of_closedPoint_mem l mem).ge (show x ∈ (⊤ : (Spec (.of R)).Opens)
      from trivial)
  let v := IsOpenImmersion.lift U.ι l sub
  have first : j ≫ v = a := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, show v ≫ U.ι = l from IsOpenImmersion.lift_fac _ _ _]
    exact e
  refine ⟨⟨⟨v, first, test_ext (algebraMap R K) inj ?_⟩⟩⟩
  exact (Category.assoc j v _).symm.trans
    ((congrArg (· ≫ coordinate c U s) first).trans w)

theorem poles_of_reciprocal (V W : C.Opens) (g : Γ(C, V)) (wu : W ≤ U) (wv : W ≤ V)
    (overlap : ∀ y : C, y ∈ U → y ∈ V → y ∈ W) (cover : U ⊔ V = ⊤)
    (cut : W = C.basicOpen g)
    (prod : (C.presheaf.map (homOfLE wu).op).hom s *
      (C.presheaf.map (homOfLE wv).op).hom g = 1) : BoundaryPoles U s := by
  intro x hx
  have hv : x ∈ V :=
    (TopologicalSpace.Opens.mem_sup.mp (show x ∈ U ⊔ V by rw [cover]; trivial)).resolve_left hx
  refine ⟨C.presheaf.germ V x hv g, fun h => hx (wu ?_), ?_⟩
  · rw [cut]
    exact (C.mem_basicOpen g x hv).mpr h
  · intro y hy h
    have hv' := h.mem_open V.isOpen hv
    have hw := overlap y hy hv'
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply, mul_comm]
    have e := congrArg (C.presheaf.germ W y hw).hom prod
    rw [map_mul, map_one] at e
    exact (congrArg₂ (· * ·)
      (C.presheaf.germ_res_apply (homOfLE wu) y hw s).symm
      (C.presheaf.germ_res_apply (homOfLE wv) y hw g).symm).trans e

theorem poles_of_maximal [IsIntegral C] [Nonempty U]
    (val : ∀ x : C, ValuationRing (C.presheaf.stalk x))
    (maximal : ∀ x : C, C.germToFunctionField U s ∈
      (algebraMap (C.presheaf.stalk x) C.functionField).range → x ∈ U) :
    BoundaryPoles U s := by
  intro x hx
  let z := C.germToFunctionField U s
  have outside : z ∉ (algebraMap (C.presheaf.stalk x) C.functionField).range :=
    fun h => hx (maximal x h)
  have nz : z ≠ 0 := fun eq => outside ⟨0, (map_zero _).trans eq.symm⟩
  have := val x
  obtain ⟨a, ha⟩ := (ValuationRing.isInteger_or_isInteger (C.presheaf.stalk x) z).resolve_left
    (fun h => outside h)
  refine ⟨a, ?_, ?_⟩
  · intro unit
    obtain ⟨b, eq⟩ := unit.exists_right_inv
    apply outside
    refine ⟨b, ?_⟩
    have prod := congrArg (algebraMap (C.presheaf.stalk x) C.functionField) eq
    rw [map_mul, ha, map_one] at prod
    exact mul_left_cancel₀ (inv_ne_zero nz) (prod.trans (inv_mul_cancel₀ nz).symm)
  · intro y hy h
    apply IsFractionRing.injective (C.presheaf.stalk y) C.functionField
    rw [map_mul, map_one]
    change (C.presheaf.stalkSpecializes h ≫ C.presheaf.stalkSpecializes _).hom a *
      (C.presheaf.germ U y hy ≫ C.presheaf.stalkSpecializes _).hom s = 1
    rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.germ_stalkSpecializes]
    exact (congrArg (· * z) ha).trans (inv_mul_cancel₀ nz)

theorem isProper_toSpecPolynomial_of_maximal
    {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c] (hval : ∀ x : C, ValuationRing (C.presheaf.stalk x))
    (U : C.Opens) [Nonempty U] (s : Γ(C, U))
    (hU : ∀ x : C, C.germToFunctionField U s ∈
      (algebraMap (C.presheaf.stalk x) C.functionField).range → x ∈ U) :
    IsProper ((U : Scheme.{u}).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (Polynomial.eval₂RingHom ((U.ι ≫ c).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of
          k)).inv.hom)
        (U.topIso.inv s)))) := by
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsNoetherian C := ⟨⟩
  have : CompactSpace U.toScheme :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (U : Set C))
  exact proper_coordinate c U s (poles_of_maximal U s hval hU)

end AlgebraicGeometry.Scheme.Opens
