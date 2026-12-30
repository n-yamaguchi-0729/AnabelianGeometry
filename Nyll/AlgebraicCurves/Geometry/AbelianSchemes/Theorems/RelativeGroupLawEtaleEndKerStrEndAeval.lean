/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Basic

public import Mathlib.RingTheory.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Nyll.AlgebraicCurves.Geometry.Deformation.SquareZeroDeformation
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawEtaleSchemeNsmul
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawSmoothOfRelativeDimension
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawFormallyUnramifiedSchemeNsmulIsUnit
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.EndDegree
public import Nyll.SchemeTheory.LocalGeometry.RationalPointStalk
public import Nyll.SchemeTheory.Morphisms.AffineGeometricTangentFiniteEtale

/-! # Polynomial endomorphisms with zero differential on the generator

Take the quotient of two evaluation homomorphisms that agree after reduction.
It kills the positive powers of the generator. Multiplication by the absolute
value of the constant coefficient detects the remaining infinitesimal point.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

universe u

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace RelativeGroupLaw_etale_endKerStr_endAeval_of_map_maximalIdeal_le_sq.P2mFrobSep

variable {K : Type u} [Field K]

/-- Test relative differentials at closed points, with the constants of the
ground field factored through the source algebra. -/
private theorem testDualNumbers [IsAlgClosed K] {R S : Type u} [CommRing R] [CommRing S]
    [Algebra K S] [Algebra R S] [Algebra.FiniteType K S] [Algebra.FiniteType R S]
    (base : ∀ k : K, ∃ r : R, algebraMap R S r = algebraMap K S k)
    (test : ∀ a : S →+* DualNumber K,
      (∀ c : K, a (algebraMap K S c) = algebraMap K (DualNumber K) c) →
      (∀ r : R, (a (algebraMap R S r)).snd = 0) → ∀ s, (a s).snd = 0) :
    Algebra.FormallyUnramified R S := by
  constructor
  apply (Module.support_eq_empty_iff (R := S)).mp
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨m, hm, incl⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  let q : PrimeSpectrum S := ⟨m, hm.isPrime⟩
  have nonzero : Nontrivial (m.ResidueField ⊗[S] Ω[S⁄R]) :=
    (Module.mem_support_iff_nontrivial_residueField_tensorProduct q).mp
      (Module.mem_support_mono (q := q) incl hp)
  have : Algebra.FiniteType K m.ResidueField := Algebra.FiniteType.of_surjective
    (IsScalarTower.toAlgHom K S m.ResidueField) m.algebraMap_residueField_surjective
  have : Module.Finite K m.ResidueField :=
    finite_of_finite_type_of_isJacobsonRing K m.ResidueField
  let e := RingEquiv.ofBijective (algebraMap K m.ResidueField)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := m.ResidueField))
  let x := e.symm.toRingHom.comp (algebraMap S m.ResidueField)
  have trivial (d : Derivation R S m.ResidueField) : d = 0 := by
    let a : S →+* DualNumber K :=
      { toFun s := (x s, e.symm (d s))
        map_zero' := TrivSqZeroExt.ext (map_zero x) (by
          change e.symm (d 0) = 0
          rw [map_zero, map_zero])
        map_one' := TrivSqZeroExt.ext (map_one x) (by
          change e.symm (d 1) = 0
          rw [d.map_one_eq_zero, map_zero])
        map_add' s t := TrivSqZeroExt.ext (map_add x s t) (by
          change e.symm (d (s + t)) = e.symm (d s) + e.symm (d t)
          rw [map_add, map_add])
        map_mul' s t := TrivSqZeroExt.ext (map_mul x s t) (by
          change e.symm (d (s * t)) = e.symm (algebraMap S m.ResidueField s) * e.symm (d t) +
            e.symm (d s) * e.symm (algebraMap S m.ResidueField t)
          rw [d.leibniz, Algebra.smul_def, Algebra.smul_def, map_add, map_mul, map_mul,
            mul_comm (e.symm (d s))]) }
    have kills (r : R) : (a (algebraMap R S r)).snd = 0 :=
      (congrArg e.symm (d.map_algebraMap r)).trans (map_zero _)
    have scalar (c : K) : a (algebraMap K S c) = algebraMap K (DualNumber K) c := by
      apply TrivSqZeroExt.ext
      · change e.symm (algebraMap S m.ResidueField (algebraMap K S c)) = c
        rw [← IsScalarTower.algebraMap_apply]
        exact e.symm_apply_apply c
      · obtain ⟨r, hr⟩ := base c
        rw [← hr]
        exact kills r
    apply Derivation.ext
    intro s
    exact e.symm.injective ((test a scalar kills s).trans (map_zero e.symm).symm)
  have : Subsingleton (Derivation R S m.ResidueField) :=
    ⟨fun a b => (trivial a).trans (trivial b).symm⟩
  have : Subsingleton (Ω[S⁄R] →ₗ[S] m.ResidueField) :=
    (KaehlerDifferential.linearMapEquivDerivation R S).injective.subsingleton
  have : Subsingleton (Module.Dual m.ResidueField (m.ResidueField ⊗[S] Ω[S⁄R])) :=
    (LinearMap.liftBaseChangeEquiv m.ResidueField).surjective.subsingleton
  exact not_nontrivial_iff_subsingleton.mpr
    ((Module.subsingleton_dual_iff m.ResidueField).mp inferInstance) nonzero

variable {A : Scheme.{u}} {f : A ⟶ Spec (.of K)}

private abbrev reset (K : Type u) [Field K] : DualNumber K →+* DualNumber K :=
  (algebraMap K (DualNumber K)).comp (TrivSqZeroExt.fstHom K K K).toRingHom

private abbrev reduce (K : Type u) [Field K] :
    Spec (.of (DualNumber K)) ⟶ Spec (.of (DualNumber K)) :=
  Spec.map (CommRingCat.ofHom (reset K))

private theorem constant_of_vanishing {B : CommRingCat.{u}} [IsLocalRing B]
    (t : B ⟶ CommRingCat.of (DualNumber K)) (u : K →+* B)
    (scalar : CommRingCat.ofHom u ≫ t = CommRingCat.ofHom (algebraMap K (DualNumber K)))
    (vanish : ∀ r ∈ IsLocalRing.maximalIdeal B, t.hom r = 0) :
    t ≫ CommRingCat.ofHom (reset K) = t := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    let c := (t.hom r).fst
    let s := u c
    have hs : t.hom s = algebraMap K (DualNumber K) c :=
      ConcreteCategory.congr_hom scalar c
    have mem : r - s ∈ IsLocalRing.maximalIdeal B := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro h
      have unit := h.map t.hom
      rw [map_sub, hs, TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub] at unit
      change IsUnit (c - c) at unit
      rw [sub_self] at unit
      exact not_isUnit_zero unit
    have gone := vanish _ mem
    rw [map_sub, hs, sub_eq_zero] at gone
    exact gone.symm

private theorem removeLinearPart (π : SchemeHomOver f f)
    (zero : ∀ z : A, (IsLocalRing.maximalIdeal (A.presheaf.stalk (π.val z))).map
      (π.val.stalkMap z).hom ≤ IsLocalRing.maximalIdeal (A.presheaf.stalk z) ^ 2)
    (a : SchemeHomOver (SquareZero.toBase K K) f) :
    reduce K ≫ a.val ≫ π.val = a.val ≫ π.val := by
  let z := a.val (IsLocalRing.closedPoint (DualNumber K))
  let y := π.val z
  let b := Scheme.stalkClosedPointTo a.val
  let t := π.val.stalkMap z ≫ b
  have center : Spec.map t ≫ A.fromSpecStalk y = a.val ≫ π.val := by
    unfold t b y z
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have scalar : CommRingCat.ofHom (stalkAlgebraMap f y) ≫ t =
      CommRingCat.ofHom (algebraMap K (DualNumber K)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra f y,
      ← Category.assoc, center, Category.assoc, π.property]
    exact a.property
  have vanishes : (IsLocalRing.maximalIdeal (A.presheaf.stalk z) ^ 2).map b.hom = ⊥ := by
    have incl : (IsLocalRing.maximalIdeal (A.presheaf.stalk z)).map b.hom ≤
        TrivSqZeroExt.kerIdeal K K := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro r hr
      change (b.hom r).fst = 0
      apply by_contradiction
      intro h
      exact (IsLocalRing.mem_maximalIdeal _).mp hr
        ((isUnit_map_iff b.hom r).mp (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
          (isUnit_iff_ne_zero.mpr h)))
    apply le_bot_iff.mp
    rw [Ideal.map_pow]
    exact (Ideal.pow_right_mono incl 2).trans (TrivSqZeroExt.kerIdeal_sq K K).le
  have constant := constant_of_vanishing t (stalkAlgebraMap f y) scalar (by
    intro r mem
    have mem' := Ideal.mem_map_of_mem b.hom (zero z (Ideal.mem_map_of_mem _ mem))
    rw [vanishes, Ideal.mem_bot] at mem'
    exact mem')
  rw [← center, reduce, ← Spec.map_comp_assoc, constant]

private theorem detect (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (π : SchemeHomOver f f) (G : Polynomial ℤ) (hG : (G.coeff 0 : K) ≠ 0)
    (kill : ∀ a : SchemeHomOver (SquareZero.toBase K K) f,
      reduce K ≫ a.val ≫ π.val = a.val ≫ π.val)
    (a : SchemeHomOver (SquareZero.toBase K K) f)
    (eq : reduce K ≫ a.val ≫ (L.endAeval hc π G).val = a.val ≫ (L.endAeval hc π G).val) :
    reduce K ≫ a.val = a.val := by
  let t := SquareZero.toBase K K
  let i := SquareZero.basePoint K K
  have r : reduce K = t ≫ i :=
    Spec.map_comp (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)
      (CommRingCat.ofHom (algebraMap K (DualNumber K)))
  have it : i ≫ t = 𝟙 _ := SquareZero.basePoint_toBase K K
  let b : SchemeHomOver t f := ⟨reduce K ≫ a.val, by
    rw [Category.assoc, a.property, r, Category.assoc, it, Category.comp_id]⟩
  let := L.pointCommGroup hc f
  let := L.pointCommGroup hc t
  let := L.pointGroup (i ≫ t)
  let D : SchemeHomOver f f →* SchemeHomOver t f := L.pointEvalHom b / L.pointEvalHom a
  have one : D (schemeHomOverNpow π 0) = b / a := by
    change (L.pointEvalHom b (schemeHomOverNpow π 0)) /
      (L.pointEvalHom a (schemeHomOverNpow π 0)) = _
    rw [schemeHomOverNpow_zero]
    exact congrArg₂ (· / ·) (schemeHomOverComp_id_right b) (schemeHomOverComp_id_right a)
  have later (n : ℕ) : D (schemeHomOverNpow π (n + 1)) = 1 := by
    change L.pointEvalHom b (schemeHomOverNpow π (n + 1)) /
      L.pointEvalHom a (schemeHomOverNpow π (n + 1)) = 1
    apply div_eq_one.mpr
    apply Subtype.ext
    change (reduce K ≫ a.val) ≫ (schemeHomOverNpow π n).val ≫ π.val = _
    have same := kill (L.pointEvalHom a (schemeHomOverNpow π n))
    change reduce K ≫ (a.val ≫ (schemeHomOverNpow π n).val) ≫ π.val =
      (a.val ≫ (schemeHomOverNpow π n).val) ≫ π.val at same
    rw [Category.assoc]
    simp only [Category.assoc] at same
    exact same
  have unity : D (L.endAeval hc π G) = 1 := by
    change L.pointEvalHom b (L.endAeval hc π G) / L.pointEvalHom a (L.endAeval hc π G) = 1
    exact div_eq_one.mpr (Subtype.ext ((Category.assoc _ _ _).trans eq))
  change D (∏ n ∈ Finset.range (G.natDegree + 1), schemeHomOverNpow π n ^ G.coeff n) = 1 at unity
  rw [map_prod, Finset.prod_range_succ'] at unity
  simp only [map_zpow, later, one_zpow, Finset.prod_const_one, one_mul, one] at unity
  let n := (G.coeff 0).natAbs
  have invertible : IsUnit (n : K) := by
    by_contra h
    have hz : (n : K) = 0 := not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr h)
    apply hG
    have sign : (G.coeff 0).sign * (n : ℤ) = G.coeff 0 := Int.sign_mul_natAbs _
    rw [← sign, Int.cast_mul, Int.cast_natCast, hz, mul_zero]
  have power : (b / a) ^ n = 1 := by
    rw [← zpow_natCast, show (n : ℤ) = G.coeff 0 * (G.coeff 0).sign from
      (Int.sign_mul_self_eq_natAbs _).symm.trans (mul_comm _ _), zpow_mul, unity, one_zpow]
  have red : i ≫ b.val = i ≫ a.val := by
    change i ≫ reduce K ≫ a.val = _
    rw [r, Category.assoc t, ← Category.assoc i t, it, Category.id_comp]
  let restriction := L.restrictionHom t (i ≫ t) i rfl
  have erased : restriction (b / a) = 1 := by
    rw [map_div, show restriction b = restriction a from Subtype.ext red, div_self']
  have same := L.eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit n invertible
    (.of (DualNumber K)) (.of K) (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)
    (fun c => ⟨TrivSqZeroExt.inl c, rfl⟩) (TrivSqZeroExt.kerIdeal_sq K K)
    t (b / a) erased power
  exact congrArg Subtype.val (div_eq_one.mp same)

theorem formallyUnramified_endAeval (f : A ⟶ Spec (.of K))
    [IsAlgClosed K] [LocallyOfFiniteType f] (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (π : SchemeHomOver f f)
    (hdπ : ∀ x : A, (IsLocalRing.maximalIdeal (A.presheaf.stalk (π.val x))).map
      (π.val.stalkMap x).hom ≤ IsLocalRing.maximalIdeal (A.presheaf.stalk x) ^ 2)
    (G : Polynomial ℤ) (hG : (G.coeff 0 : K) ≠ 0) :
    FormallyUnramified (L.endAeval hc π G).val := by
  let β := L.endAeval hc π G
  have : LocallyOfFiniteType β.val := by
    have : LocallyOfFiniteType (β.val ≫ f) := by rw [β.property]; infer_instance
    exact locallyOfFiniteType_of_comp β.val f
  constructor
  intro U hU V hV inc
  let d := β.val.appLE U V inc
  let s := Spec.preimage (hV.fromSpec ≫ f)
  let u := Spec.preimage (hU.fromSpec ≫ f)
  have comm : u ≫ d = s := by
    apply Spec.map_injective
    unfold u d s
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec β.val hU hV inc, Category.assoc, β.property]
  let : Algebra Γ(A, U) Γ(A, V) := d.hom.toAlgebra
  let : Algebra K Γ(A, V) := s.hom.toAlgebra
  have : Algebra.FiniteType Γ(A, U) Γ(A, V) := β.val.finiteType_appLE hU hV inc
  have : Algebra.FiniteType K Γ(A, V) := by
    have ft : LocallyOfFiniteType (Spec.map s) := by
      unfold s
      rw [Spec.map_preimage]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ft
  change Algebra.FormallyUnramified Γ(A, U) Γ(A, V)
  apply testDualNumbers (K := K) (R := Γ(A, U)) (S := Γ(A, V))
    (fun c => ⟨u.hom c, congrArg (fun h => CommRingCat.Hom.hom h c) comm⟩)
  intro a scalar vanish
  let w := Spec.map (CommRingCat.ofHom a) ≫ hV.fromSpec
  have over : w ≫ f = SquareZero.toBase K K := by
    unfold w
    rw [Category.assoc, ← Spec.map_preimage (hV.fromSpec ≫ f),
      ← Spec.map_comp]
    exact congrArg Spec.map (show s ≫ CommRingCat.ofHom a =
      CommRingCat.ofHom (algebraMap K (DualNumber K)) from
      CommRingCat.hom_ext (RingHom.ext scalar))
  have eq : reduce K ≫ w ≫ β.val = w ≫ β.val := by
    have fixed : (d ≫ CommRingCat.ofHom a) ≫ CommRingCat.ofHom (reset K) =
        d ≫ CommRingCat.ofHom a :=
      CommRingCat.hom_ext (RingHom.ext fun r => TrivSqZeroExt.ext rfl (vanish r).symm)
    have image : w ≫ β.val = Spec.map (d ≫ CommRingCat.ofHom a) ≫ hU.fromSpec := by
      unfold d
      rw [Spec.map_comp, Category.assoc (Spec.map _)
        (Spec.map (β.val.appLE U V inc)), IsAffineOpen.SpecMap_appLE_fromSpec β.val hU hV inc]
      exact Category.assoc _ _ _
    rw [image, reduce, ← Spec.map_comp_assoc, fixed]
  have fixed := detect L hc π G hG (removeLinearPart π hdπ) ⟨w, over⟩ eq
  have maps : CommRingCat.ofHom a ≫ CommRingCat.ofHom (reset K) = CommRingCat.ofHom a := by
    apply Spec.map_injective
    apply (cancel_mono hV.fromSpec).mp
    rw [Spec.map_comp, Category.assoc]
    exact fixed
  intro b
  exact congrArg (fun z : DualNumber K => z.snd) (ConcreteCategory.congr_hom maps.symm b)

end RelativeGroupLaw_etale_endKerStr_endAeval_of_map_maximalIdeal_le_sq.P2mFrobSep
end AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs

namespace GoodReductionJacobian.RelativeGroupLaw

open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open RelativeGroupLaw_etale_endKerStr_endAeval_of_map_maximalIdeal_le_sq.P2mFrobSep

theorem etale_endKerStr_endAeval_of_map_maximalIdeal_le_sq
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle K f)
    (π : SchemeHomOver f f)
    (hdπ : ∀ x : A, (IsLocalRing.maximalIdeal (A.presheaf.stalk (π.val.base x))).map (π.val.stalkMap
      x).hom ≤
      IsLocalRing.maximalIdeal (A.presheaf.stalk x) ^ 2)
    (G : Polynomial ℤ) (hG : ((G.coeff 0 : ℤ) : K) ≠ 0) :
    Etale (L.endKerStr (L.endAeval hc π G)) := by
  have : Smooth f := hA.smooth
  obtain ⟨n, smooth⟩ := L.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  apply MorphismProperty.of_isPullback (P := @Etale) (L.endKer_cartesian (L.endAeval hc π G))
  exact scheme_etale_of_formallyUnramified_of_smoothOfRelativeDimension (g := f) n
    (by rw [(L.endAeval hc π G).property]; exact smooth) smooth
    (formallyUnramified_endAeval f L hc π hdπ G hG)

end GoodReductionJacobian.RelativeGroupLaw
