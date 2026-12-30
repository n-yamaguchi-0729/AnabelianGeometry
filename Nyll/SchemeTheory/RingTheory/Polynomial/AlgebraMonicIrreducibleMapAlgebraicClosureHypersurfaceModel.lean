/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Localization.Finiteness

import Nyll.SchemeTheory.RingTheory.GenericFiber.Finite
public import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Nyll.SchemeTheory.RingTheory.AlgebraNeZeroAlgebraicIndependentIsIntegralPowSmul
public import Nyll.SchemeTheory.RingTheory.Polynomial.PolynomialIrreducibleMapMapAlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import StacksFrontier.FieldTheory.IntegralPrimitiveElement
import StacksFrontier.RingTheory.NoetherNormalization

/-!
# A hypersurface model after localizing the base

Use the finite subalgebra supplied by generic Noether normalization. Over its
fraction field the separable closure has an integral primitive element. Clear
its denominator inside the finite subalgebra, then clear the denominators of
one Frobenius power of a finite family of module generators.
-/

@[expose] public section

namespace AlgebraicCurves.Foundations.FieldTheory.Proofs.SeparableHypersurfaceModel

universe u v w

open _root_.Polynomial
open scoped IntermediateField

namespace P2mHypModel

section SepPow

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem exists_isSeparable_pow (q : ℕ) [ExpChar F q] {t : E} (ht : IsIntegral F t) :
    ∃ n : ℕ, IsSeparable F (t ^ q ^ n) := by
  let D := F⟮t⟯
  have : FiniteDimensional F D := IntermediateField.adjoin.finiteDimensional ht
  let S := separableClosure F D
  have : IsPurelyInseparable S D := separableClosure.isPurelyInseparable F D
  have : ExpChar S q := expChar_of_injective_algebraMap (algebraMap F S).injective q
  let x : D := ⟨t, IntermediateField.mem_adjoin_simple_self F t⟩
  obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem S q x
  have sep : IsSeparable F (x ^ q ^ n) := mem_separableClosure_iff.mp
    (show x ^ q ^ n ∈ S by rw [← hz]; exact z.property)
  exact ⟨n, by simpa only [map_pow] using! sep.map D.val Subtype.val_injective⟩

theorem isSeparable_pow_add (q : ℕ) [ExpChar F q] {t : E} {n : ℕ} (h : IsSeparable F (t ^ q ^ n))
  (m : ℕ) :
    IsSeparable F (t ^ q ^ (n + m)) := by
  rw [pow_add, pow_mul]
  exact mem_separableClosure_iff.mp (pow_mem (mem_separableClosure_iff.mpr h) _)

end SepPow

section FracRange

variable {k R L K : Type*} [Field k] [CommRing R] [IsDomain R] [Field L] [Field K]
  [Algebra k R] [Algebra R L] [Algebra k L] [IsScalarTower k R L]
  [Algebra R K] [IsFractionRing R K] [Algebra K L] [IsScalarTower R K L]

omit [IsDomain R] in
theorem coe_adjoin_range_eq_range :
    (IntermediateField.adjoin k (Set.range (algebraMap R L)) : Set L) = Set.range (algebraMap K L)
      := by
  have closure : (algebraMap K L).fieldRange = Subfield.closure (Set.range (algebraMap R L)) :=
    IsFractionRing.ringHom_fieldRange_eq_of_comp_eq
      (IsScalarTower.algebraMap_eq R K L).symm
  suffices eq : (IntermediateField.adjoin k (Set.range (algebraMap R L))).toSubfield =
      (algebraMap K L).fieldRange from congrArg (fun U : Subfield L => (U : Set L)) eq
  rw [closure, IntermediateField.adjoin_toSubfield]
  congr 1
  apply Set.union_eq_self_of_subset_left
  intro x hx
  obtain ⟨c, rfl⟩ := hx
  exact ⟨algebraMap k R c, (IsScalarTower.algebraMap_apply k R L c).symm⟩

omit [IsDomain R] in
theorem forall_isSeparable_mem_range
    (hgi : ∀ θ : L, IsSeparable (IntermediateField.adjoin k (Set.range (algebraMap R L))) θ →
      θ ∈ IntermediateField.adjoin k (Set.range (algebraMap R L))) :
    ∀ θ : L, IsSeparable K θ → θ ∈ (algebraMap K L).range := by
  let D := IntermediateField.adjoin k (Set.range (algebraMap R L))
  have image : (D : Set L) = Set.range (algebraMap K L) :=
    coe_adjoin_range_eq_range (k := k) (R := R) (L := L) (K := K)
  let φ : K →+* D := (algebraMap K L).codRestrict D (fun c => by
    change algebraMap K L c ∈ (D : Set L)
    rw [image]
    exact ⟨c, rfl⟩)
  have onto : Function.Surjective φ := by
    intro c
    have hc : (c : L) ∈ (D : Set L) := c.property
    rw [image] at hc
    obtain ⟨a, ha⟩ := hc
    exact ⟨a, Subtype.ext ha⟩
  let e := RingEquiv.ofBijective φ ⟨φ.injective, onto⟩
  intro x hx
  have sep : IsSeparable D x :=
    IsSeparable.of_equiv_equiv e (RingEquiv.refl L) (RingHom.ext fun _ => rfl) hx
  have mem : x ∈ (D : Set L) := hgi x sep
  rw [image] at mem
  exact mem

end FracRange

theorem exists_ne_zero_map_eq_C_mul {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {d : ℕ} (p : MvPolynomial (Fin d) K) :
    ∃ ρ : R, ρ ≠ 0 ∧ ∃ p₀ : MvPolynomial (Fin d) R,
      MvPolynomial.map (algebraMap R K) p₀ = MvPolynomial.C (algebraMap R K ρ) * p := by
  let : Algebra (MvPolynomial (Fin d) R) (MvPolynomial (Fin d) K) :=
    MvPolynomial.algebraMvPolynomial
  have := MvPolynomial.isLocalization (σ := Fin d) (nonZeroDivisors R) K
  obtain ⟨⟨a, ⟨_, c, hc, rfl⟩⟩, eq⟩ := IsLocalization.surj
    ((nonZeroDivisors R).map (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)) p
  refine ⟨c, nonZeroDivisors.ne_zero hc, a, ?_⟩
  change p * MvPolynomial.map (algebraMap R K) (MvPolynomial.C c) =
    MvPolynomial.map (algebraMap R K) a at eq
  rw [← eq, MvPolynomial.map_C, mul_comm]

section FiniteModel

private theorem primitiveModel (A B M L : Type*) [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Field M] [Field L] [Algebra A B] [FaithfulSMul A B] [Module.Finite A B]
    [Algebra A M] [IsFractionRing A M] [Algebra B L] [IsFractionRing B L]
    [Algebra A L] [IsScalarTower A B L] [Algebra M L] [IsScalarTower A M L]
    [FiniteDimensional M L] :
    ∃ (w : B) (F : A[X]), F.Monic ∧
      F.map (algebraMap A M) = minpoly M (algebraMap B L w) ∧
      M⟮algebraMap B L w⟯ = separableClosure M L := by
  let S := separableClosure M L
  obtain ⟨P, β, monic, lifted, gen⟩ :=
    Field.exists_integral_primitive_element_of_isFractionRing (R := A) (K := M) (L := S)
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have : Algebra.IsAlgebraic A B := Algebra.IsIntegral.isAlgebraic
  have := EtaleFundamentalGroups.fractionField_isLocalization_of_algebraic A B L
    (FaithfulSMul.algebraMap_injective A B)
  obtain ⟨⟨w, ⟨_, d, hd, rfl⟩⟩, eq⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) (β : L)
  have nz := (map_ne_zero_iff _ (IsFractionRing.injective A M)).mpr (nonZeroDivisors.ne_zero hd)
  have val : algebraMap B L w = algebraMap A M d • (β : L) := by
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B L,
      mul_comm]
    exact eq.symm
  refine ⟨w, P.scaleRoots d, (monic_scaleRoots_iff _).mpr monic, ?_, ?_⟩
  · have lc : algebraMap A M P.leadingCoeff ≠ 0 := by rw [monic, map_one]; exact one_ne_zero
    have image : minpoly M β = minpoly M (β : L) :=
      (minpoly.algHom_eq S.val Subtype.val_injective β).symm
    rw [map_scaleRoots _ _ _ lc, lifted, image, val, minpoly_scaleRoots_smul nz
      (IsIntegral.of_finite M (β : L))]
  · rw [val, IntermediateField.adjoin_simple_smul nz, ← IntermediateField.lift_adjoin_simple,
      gen, IntermediateField.lift_top]

private theorem powerModel (A B M L : Type*) [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Field M] [Field L] [Algebra A B] [Module.Finite A B]
    [Algebra A M] [IsFractionRing A M] [Algebra B L] [IsFractionRing B L]
    [Algebra A L] [IsScalarTower A B L] [Algebra M L] [IsScalarTower A M L]
    [FiniteDimensional M L] (w : B) (gen : M⟮algebraMap B L w⟯ = separableClosure M L) :
    ∃ (g : A) (m : ℕ), g ≠ 0 ∧ 0 < m ∧
      ∀ b : B, algebraMap A B g * b ^ m ∈ Algebra.adjoin A ({w} : Set B) := by
  classical
  let S := separableClosure M L
  have : IsPurelyInseparable S L := separableClosure.isPurelyInseparable M L
  have : FiniteDimensional S L := Module.Finite.of_restrictScalars_finite M S L
  obtain ⟨q, hq⟩ := ExpChar.exists S
  have : ExpChar L q := expChar_of_injective_algebraMap (algebraMap S L).injective q
  have : ExpChar B q := (algebraMap B L).expChar (IsFractionRing.injective B L) q
  let n := IsPurelyInseparable.exponent S L
  let T := Algebra.adjoin A ({w} : Set B)
  have denominator (b : B) : ∃ a : A, a ≠ 0 ∧ algebraMap A B a * b ^ q ^ n ∈ T := by
    have mem : algebraMap B L b ^ q ^ n ∈ M⟮algebraMap B L w⟯ := by
      rw [gen]
      obtain ⟨y, hy⟩ := IsPurelyInseparable.exponent_def' S q (algebraMap B L b)
      change algebraMap B L b ^ q ^ IsPurelyInseparable.exponent S L ∈ S
      rw [← hy]
      exact y.property
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (IsIntegral.of_finite M (algebraMap B L w)).isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at mem
    obtain ⟨P, hP⟩ := mem
    let : Algebra A[X] M[X] := Polynomial.algebra A M
    have := Polynomial.isLocalization (nonZeroDivisors A) M
    obtain ⟨⟨G, ⟨_, a, ha, rfl⟩⟩, hG⟩ :=
      IsLocalization.surj ((nonZeroDivisors A).map Polynomial.C) P
    change P * (Polynomial.C a).map (algebraMap A M) = G.map (algebraMap A M) at hG
    refine ⟨a, nonZeroDivisors.ne_zero ha, ?_⟩
    have val : algebraMap A B a * b ^ q ^ n = aeval w G := by
      apply IsFractionRing.injective B L
      erw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, ← aeval_algebraMap_apply,
        ← aeval_map_algebraMap M, ← hG, map_mul, hP, Polynomial.map_C, aeval_C,
        ← IsScalarTower.algebraMap_apply, mul_comm]
    rw [val, show T = (aeval w : A[X] →ₐ[A] B).range from
      Algebra.adjoin_singleton_eq_range_aeval A w]
    exact ⟨G, rfl⟩
  choose a nz good using denominator
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  let g := ∏ b ∈ s, a b
  refine ⟨g, q ^ n, Finset.prod_ne_zero_iff.mpr (fun b _ => nz b),
    pow_pos (expChar_pos S q) n, fun b => ?_⟩
  have mem : b ∈ Submodule.span A (s : Set B) := by rw [hs]; exact Submodule.mem_top
  induction mem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht⟩ : a x ∣ g := Finset.dvd_prod_of_mem a hx
    rw [ht, map_mul, mul_comm (algebraMap A B (a x)), mul_assoc]
    exact T.mul_mem (T.algebraMap_mem t) (good x)
  | zero =>
    rw [zero_pow (pow_ne_zero n (expChar_pos S q).ne'), mul_zero]
    exact T.zero_mem
  | add x y _ _ hx hy =>
    rw [add_pow_expChar_pow, mul_add]
    exact T.add_mem hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, mul_pow, mul_left_comm]
    exact T.mul_mem (T.pow_mem (T.algebraMap_mem c) _) hx

end FiniteModel

section Main

variable (k : Type u) [Field k] {R : Type v} {C : Type w} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing C] [IsDomain C] [Algebra k C] [Algebra R C]
    [IsScalarTower k R C] [Algebra.FiniteType R C] [FaithfulSMul R C]

attribute [local instance 2000] Algebra.toSMul in
omit [Algebra.FiniteType k R] in
theorem main
    (hgi : ∀ θ : FractionRing C,
      IsSeparable (IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) θ →
      θ ∈ IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) :
    ∃ r : R, r ≠ 0 ∧ ∃ (d : ℕ) (z : Fin d → C) (w : C) (F : Polynomial (MvPolynomial (Fin d) R))
      (g : MvPolynomial (Fin d) R),
      AlgebraicIndependent R z ∧ F.Monic ∧
      F.eval₂ (MvPolynomial.aeval z : MvPolynomial (Fin d) R →ₐ[R] C).toRingHom w = 0 ∧
      Irreducible (F.map (MvPolynomial.map (algebraMap R (AlgebraicClosure (FractionRing R))))) ∧
      g ≠ 0 ∧
      (∀ c : C, ∃ m M : ℕ, 0 < M ∧
        ((MvPolynomial.aeval z g) ^ m * c) ^ M ∈ Algebra.adjoin R (insert w (Set.range z))) ∧
      (∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin R (Set.range z)) (r ^ n • c)) := by
  classical
  obtain ⟨d, B, y, r, hr, inj, fin, cover⟩ := exists_subalgebra_finite_inj_aeval_pow_smul_mem R C
  let K := FractionRing R
  let L := FractionRing C
  let A := MvPolynomial (Fin d) R
  let D := MvPolynomial (Fin d) K
  let M := FractionRing D
  let f : A →ₐ[R] B := MvPolynomial.aeval y
  let z : Fin d → C := B.val ∘ y
  have comp : B.val.comp f = MvPolynomial.aeval z := by
    unfold f
    rw [MvPolynomial.comp_aeval]
    rfl
  have independent : AlgebraicIndependent R z := by
    change Function.Injective (MvPolynomial.aeval z : A →ₐ[R] C)
    rw [← comp]
    exact Subtype.val_injective.comp inj
  let : Algebra A B := f.toRingHom.toAlgebra
  have : Module.Finite A B := fin
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr inj
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have : Algebra.IsAlgebraic A B := Algebra.IsIntegral.isAlgebraic
  let : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  have : IsScalarTower k R L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k C L, IsScalarTower.algebraMap_apply k R C,
      IsScalarTower.algebraMap_apply R C L]
  let j := IsScalarTower.toAlgHom R C L
  let x := j ∘ z
  have independent' : AlgebraicIndependent R x := by
    change Function.Injective (MvPolynomial.aeval x : A →ₐ[R] L)
    have eq : j.comp (MvPolynomial.aeval z) = (MvPolynomial.aeval x : A →ₐ[R] L) := by
      rw [MvPolynomial.comp_aeval]
      rfl
    rw [← eq]
    exact (IsFractionRing.injective C L).comp independent
  have : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic (R := R) (S := K) (nonZeroDivisors R)
  have independentK : AlgebraicIndependent K x := independent'.extendScalars K
  let : Algebra D L := (MvPolynomial.aeval x : D →ₐ[K] L).toRingHom.toAlgebra
  have : FaithfulSMul D L := (faithfulSMul_iff_algebraMap_injective D L).mpr independentK
  let : Algebra M L := FractionRing.liftAlgebra D L
  have : IsScalarTower D M L := FractionRing.isScalarTower_liftAlgebra D L
  let : Algebra A D := MvPolynomial.algebraMvPolynomial
  let : Algebra A M := ((algebraMap D M).comp (algebraMap A D)).toAlgebra
  have : IsScalarTower A D M := IsScalarTower.of_algebraMap_eq
    (R := A) (S := D) (A := M) fun _ => rfl
  have := MvPolynomial.isLocalization (σ := Fin d) (nonZeroDivisors R) K
  let U := (nonZeroDivisors R).map (MvPolynomial.C : R →+* A)
  have := IsLocalization.localization_localization_isLocalization U (nonZeroDivisors D) M
  have : IsFractionRing A M := IsFractionRing.of_semifield_isLocalization
    (IsLocalization.localizationLocalizationSubmodule U (nonZeroDivisors D)) M
  let : Algebra B L := (j.comp B.val).toRingHom.toAlgebra
  have : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective B L).mpr
    ((IsFractionRing.injective C L).comp Subtype.val_injective)
  have : IsFractionRing B L := by
    apply IsFractionRing.of_field
    intro t
    obtain ⟨a,b,_,eq⟩ := IsFractionRing.div_surjective (A := C) t
    obtain ⟨m,hm⟩ := cover a
    obtain ⟨n,hn⟩ := cover b
    let u : B := ⟨r ^ m • a, hm⟩
    let v : B := ⟨r ^ n • b, hn⟩
    refine ⟨r ^ n • u, r ^ m • v, ?_⟩
    change t = algebraMap C L (r ^ n • r ^ m • a) / algebraMap C L (r ^ m • r ^ n • b)
    rw [smul_smul, smul_smul, mul_comm (r ^ n), Algebra.smul_def, Algebra.smul_def,
      map_mul (algebraMap C L), map_mul (algebraMap C L), mul_div_mul_left _ _
        ((map_ne_zero_iff _ (IsFractionRing.injective C L)).mpr
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R C)).mpr
          (mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ hr))))]
    exact eq.symm
  let : Algebra A L := ((algebraMap B L).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A M L := IsScalarTower.of_algebraMap_eq fun p => by
    rw [IsScalarTower.algebraMap_apply A D M, ← IsScalarTower.algebraMap_apply D M L]
    change j ((B.val.comp f) p) = MvPolynomial.aeval x (MvPolynomial.map (algebraMap R K) p)
    rw [comp, MvPolynomial.aeval_map_algebraMap]
    exact MvPolynomial.comp_aeval_apply z j p
  have := EtaleFundamentalGroups.fractionField_isLocalization_of_algebraic A B L
    (FaithfulSMul.algebraMap_injective A B)
  have : FiniteDimensional M L := Module.Finite.of_isLocalization A B
    (Rₚ := M) (Sₚ := L) (nonZeroDivisors A)
  obtain ⟨w,F,monic,eq,gen⟩ := primitiveModel A B M L
  obtain ⟨g,m,hg,hm,scaleIn⟩ := powerModel A B M L w gen
  have root : aeval w F = 0 := by
    apply IsFractionRing.injective B L
    rw [map_zero, ← aeval_algebraMap_apply, ← aeval_map_algebraMap M, eq, minpoly.aeval]
  let P := F.map (MvPolynomial.map (algebraMap R K))
  have natural : P.map (algebraMap D M) = minpoly M (algebraMap B L w) := by
    rw [show P = F.map (algebraMap A D) from rfl, Polynomial.map_map]
    exact eq
  have sep : IsSeparable M (algebraMap B L w) :=
    mem_separableClosure_iff.mp
      (gen ▸ IntermediateField.mem_adjoin_simple_self M (algebraMap B L w))
  have irreducible : Irreducible (P.map (algebraMap D M)) := by
    rw [natural]
    exact minpoly.irreducible (IsIntegral.of_finite M _)
  have separable : (P.map (algebraMap D M)).Separable := by rw [natural]; exact sep
  have vanishes : P.eval₂ (algebraMap D L) (algebraMap B L w) = 0 := by
    change aeval (algebraMap B L w) P = 0
    rw [← aeval_map_algebraMap M, natural, minpoly.aeval]
  have sc := forall_isSeparable_mem_range (k := k) (R := R) (L := L) (K := K) hgi
  have absIrr :=
    Polynomial.irreducible_map_map_algebraicClosure_of_separable_of_forall_isSeparable_mem_range
      sc x independentK (algebraMap B L w) P (monic.map _) irreducible separable vanishes
  have compatible : (MvPolynomial.map (algebraMap K (AlgebraicClosure K))).comp
      (MvPolynomial.map (σ := Fin d) (algebraMap R K)) =
      MvPolynomial.map (algebraMap R (AlgebraicClosure K)) := by
    apply RingHom.ext
    intro p
    rw [RingHom.comp_apply, MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq]
  unfold P at absIrr
  rw [Polynomial.map_map, compatible] at absIrr
  let G := MvPolynomial.C r * g
  have nz : G ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr hr) hg
  refine ⟨r, hr, d, z, w, F, G, independent, monic, ?_, absIrr, nz, ?_, ?_⟩
  · rw [← comp]
    have van := congrArg B.val.toRingHom root
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at van
    exact van
  · let T := Algebra.adjoin R (insert (w : C) (Set.range z))
    have mapsBase (p : A) : (algebraMap A B p : C) ∈ T := by
      have sub : Algebra.adjoin R (Set.range z) ≤ T :=
        Algebra.adjoin_mono (Set.subset_insert _ _)
      apply sub
      rw [Algebra.adjoin_range_eq_range_aeval, ← comp]
      exact ⟨p, rfl⟩
    have includePower (b : B) : (algebraMap A B g : C) * (b : C) ^ m ∈ T := by
      change ((algebraMap A B g * b ^ m : B) : C) ∈ T
      have maps (a : B) (ha : a ∈ Algebra.adjoin A ({w} : Set B)) : (a : C) ∈ T := by
        induction ha using Algebra.adjoin_induction with
        | mem x hx =>
          obtain rfl := Set.mem_singleton_iff.mp hx
          exact Algebra.subset_adjoin (Set.mem_insert _ _)
        | algebraMap c => exact mapsBase c
        | add x y _ _ hx hy => exact T.add_mem hx hy
        | mul x y _ _ hx hy => exact T.mul_mem hx hy
      exact maps _ (scaleIn b)
    intro c
    obtain ⟨n,hn⟩ := cover c
    let b : B := ⟨r ^ n • c, hn⟩
    let a : C := algebraMap A B g
    have value : MvPolynomial.aeval z G = algebraMap R C r * a := by
      rw [show G = MvPolynomial.C r * g from rfl, map_mul, MvPolynomial.aeval_C, ← comp]
      rfl
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    refine ⟨n + 1, m, hm, ?_⟩
    have factor : (MvPolynomial.aeval z G) ^ (n + 1) * c =
        (algebraMap R C r * a ^ n) * (a * (b : C)) := by
      rw [value, show (b : C) = r ^ n • c from rfl, Algebra.smul_def, map_pow, mul_pow,
        pow_succ, pow_succ]
      ac_rfl
    rw [factor, mul_pow]
    apply T.mul_mem (T.pow_mem (T.mul_mem (T.algebraMap_mem r) (T.pow_mem (mapsBase g) n)) m)
    have step : (a * (b : C)) ^ m = a ^ t * (a * (b : C) ^ m) := by
      rw [mul_pow, ht, pow_succ a, mul_assoc]
    rw [step]
    exact T.mul_mem (T.pow_mem (mapsBase g) t) (includePower b)
  · intro c
    obtain ⟨n,hn⟩ := cover c
    let b : B := ⟨r ^ n • c, hn⟩
    have int : (B.val.comp f).toRingHom.IsIntegralElem (r ^ n • c) :=
      (RingHom.Finite.to_isIntegral (show f.toRingHom.Finite from fin) b).map B.val.toRingHom
    refine ⟨n, ?_⟩
    rw [Algebra.adjoin_range_eq_range_aeval, ← comp]
    exact RingHom.IsIntegralElem.of_comp (f := (B.val.comp f).rangeRestrict.toRingHom)
      (g := algebraMap (B.val.comp f).range C) int

end Main

end P2mHypModel
end AlgebraicCurves.Foundations.FieldTheory.Proofs.SeparableHypersurfaceModel

namespace Algebra

open _root_.AlgebraicCurves.Foundations.FieldTheory.Proofs.SeparableHypersurfaceModel
universe u v w
open _root_.Polynomial
open scoped _root_.IntermediateField


theorem exists_monic_irreducible_map_algebraicClosure_hypersurfaceModel_of_forall_isSeparable
    (k : Type u) [Field k] {R : Type v} {C : Type w} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing C] [IsDomain C] [Algebra k C] [Algebra R C]
    [IsScalarTower k R C] [Algebra.FiniteType R C] [FaithfulSMul R C]
    (hgi : ∀ θ : FractionRing C,
      IsSeparable (IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) θ →
      θ ∈ IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) :
    ∃ r : R, r ≠ 0 ∧ ∃ (d : ℕ) (z : Fin d → C) (w : C) (F : Polynomial (MvPolynomial (Fin d) R))
      (g : MvPolynomial (Fin d) R),
      AlgebraicIndependent R z ∧ F.Monic ∧
      F.eval₂ (MvPolynomial.aeval z : MvPolynomial (Fin d) R →ₐ[R] C).toRingHom w = 0 ∧
      Irreducible (F.map (MvPolynomial.map (algebraMap R (AlgebraicClosure (FractionRing R))))) ∧
      g ≠ 0 ∧
      (∀ c : C, ∃ m M : ℕ, 0 < M ∧
        ((MvPolynomial.aeval z g) ^ m * c) ^ M ∈ Algebra.adjoin R (insert w (Set.range z))) ∧
      (∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin R (Set.range z)) (r ^ n • c)) :=
  P2mHypModel.main k hgi
end Algebra
