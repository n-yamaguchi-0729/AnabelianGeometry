/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.RayEquivalence
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.DecompositionFrobeniusComparison
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.AbsoluteConstantFrobenius

/-! # Frobenius in the actual ray quotients -/

public section

namespace Nyll.NeukirchUchida.Positive

open AlgebraicCurve LocalClassFieldTheory FunctionField FunctionField.RayClass
open IsLocalRing ClassFormation RamificationTheory.HilbertRamification.ValuationSubring

section Degree

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {U : ValuationSubring A}

local notation "Ω" => SeparableClosure K
local notation "R" => ResidueField (U.comap (algebraMap K A))

private theorem lift_constants (C : Type*) [Field C] [Algebra C K] [Algebra C Ω]
    [IsScalarTower C K Ω] (hc : ∀ c : C, algebraMap C K c ∈ U.comap (algebraMap K A))
    (g : U.decompositionSubgroup K) (q : ℕ)
    (hg : ∀ z : ResidueField U, residueAction K U g z = z ^ q) (c : separableClosure C Ω) :
    standardSepGalois K A g.val (c : Ω) = (c : Ω) ^ q := by
  let D := separableClosure C Ω
  let j : D →+* A := (standardSepMap K A).toRingHom.comp (algebraMap D Ω)
  have htop : U.comap j = ⊤ := by
    apply ValuationSubring.eq_top_of_comap_eq_top (K := C)
    apply top_unique
    intro d _
    change standardSepMap K A (algebraMap D Ω (algebraMap C D d)) ∈ U
    rw [← IsScalarTower.algebraMap_apply C D Ω, IsScalarTower.algebraMap_apply C K Ω,
      AlgHom.commutes]
    exact hc d
  let r := j.codRestrict U (fun x ↦ show x ∈ U.comap j from htop.symm ▸
    ValuationSubring.mem_top x)
  let τ := standardSepGalois K A g.val
  let s := (τ.restrictScalars C).restrictNormal D
  have he : (s c : Ω) = τ (c : Ω) :=
    AlgEquiv.restrictNormal_commutes (τ.restrictScalars C) D c
  have hs : r (s c) = g • r c := by
    apply Subtype.ext
    change standardSepMap K A (s c : Ω) = g.val (standardSepMap K A (c : Ω))
    rw [he]
    exact standardSepMap_apply g.val c
  have hp : s c = c ^ q := by
    apply ((residue U).comp r).injective
    rw [map_pow, RingHom.comp_apply, hs, ResidueField.residue_smul]
    exact hg _
  exact he.symm.trans (congrArg (fun z : D ↦ (z : Ω)) hp)

variable {k : Type*} [Field k] [Finite k] [Algebra k K] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] [FunctionField k K]

/-- The norm of a closed point measured over the full constant field. -/
theorem fullConstant_norm (v : Place k K) :
    Nat.card (algebraicClosure k K) ^ (v.extendConstants (algebraicClosure k K)).deg =
      Nat.card v.ResidueField := by
  let C := algebraicClosure k K
  have : Algebra.EssFiniteType k K := essFiniteType k K
  have : Finite C := FieldTheory.finite_algebraicClosure_of_finite_base k K
  have : Finite (v.extendConstants C).ResidueField := FunctionField.finite_residueField k K v
  exact (Module.natCard_eq_pow_finrank (K := C) (V := (v.extendConstants C).ResidueField)).symm

/-- Arithmetic Frobenius on the residue field has the normalized degree of
the place in the absolute abelianization, even with extra constants. -/
theorem curveAbelianMap_frobenius (v : Place k K)
    (hu : U.comap (algebraMap K A) = v.toValuationSubring)
    (g : U.decompositionSubgroup K)
    (hg : ∀ z : ResidueField U, residueAction K U g z = z ^ Nat.card R) :
    absoluteAbelianDegree k K (curveAbelianMap K A g.val) =
      Multiplicative.ofAdd ((v.extendConstants (algebraicClosure k K)).deg : ZHat) := by
  let C := algebraicClosure k K
  have : Algebra.EssFiniteType k K := essFiniteType k K
  have : Finite C := FieldTheory.finite_algebraicClosure_of_finite_base k K
  apply (absoluteConstantDegree_eq_nat_iff C K Ω (standardSepGalois K A g.val)
    (v.extendConstants C).deg).mpr
  have hc (c : C) : algebraMap C K c ∈ U.comap (algebraMap K A) := by
    rw [hu]
    exact (v.extendConstants C).algebraMap_mem' c
  rw [fullConstant_norm v]
  rw [hu] at hg
  exact lift_constants C hc g _ hg

variable [HasPrincipalDivisors k K]

/-- A residue Frobenius lift projects to the canonical ray Frobenius at
every interior place. -/
theorem curveRay_frobenius (m : AlgebraicCurve.Modulus k K) (v : Place k K) (hv : m v = 0)
    (hu : U.comap (algebraMap K A) = v.toValuationSubring)
    (g : U.decompositionSubgroup K)
    (hg : ∀ z : ResidueField U, residueAction K U g z = z ^ Nat.card R) :
    QuotientGroup.mk' (artinRaySubgroup m) (curveAbelianMap K A g.val) =
      arithmeticRayFrobenius m v hv := by
  apply eq_arithmeticRayFrobenius_of_mem_closure_of_degree
  · rw [← (curveArtinImages v _ hu).2 m]
    exact ⟨_, ⟨g.val, g.property, rfl⟩, rfl⟩
  · rw [rayAbelianDegree_mk]
    exact curveAbelianMap_frobenius v hu g hg

end Degree

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [FunctionField k K] [FunctionField l L]
    [HasPrincipalDivisors k K] [HasPrincipalDivisors l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

variable (m : AlgebraicCurve.Modulus k K) (n : AlgebraicCurve.Modulus l L)
    (hm : ∀ v, m v ≤ 1) (hn : ∀ v, n (placeEquiv k l φ v) = m v)

local notation "γ" => curveRayEquiv k l φ m n hm hn

/-- The induced ray equivalence respects all interior arithmetic
Frobenius values. -/
theorem curveRayEquiv_frobenius (v : Place k K) (hv : m v = 0) :
    γ (arithmeticRayFrobenius m v hv) =
      arithmeticRayFrobenius n (placeEquiv k l φ v) ((hn v).trans hv) := by
  obtain ⟨u, hu⟩ := curveAbove (A := A) k v
  obtain ⟨g, hg⟩ := curve_frobenius_lift (K := K) k u.property
  let w := curveEquiv k l φ u
  have hw := placeEquiv_restrict k l φ v u hu
  have hd := (curveEquiv_eq_iff k l φ u w).mp rfl
  let s : w.val.decompositionSubgroup L := ⟨φ g.val, (hd _).mp g.property⟩
  have hs := curve_arithmetic_frobenius k l φ u.property w.property hd g s rfl hg
  rw [← curveRay_frobenius m v hv hu g hg, curveRayEquiv_apply]
  exact curveRay_frobenius n _ _ hw s hs

end Nyll.NeukirchUchida.Positive
