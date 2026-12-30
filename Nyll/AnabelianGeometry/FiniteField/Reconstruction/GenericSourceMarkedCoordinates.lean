/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceClosure
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.OriginalArithmeticDegree
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceArithmeticDegree
public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.FirstQuotientKernelRelabel
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricBasePoint
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Original marked coordinates for an actual generic field source

The actual generic-stalk isomorphism supplies the canonical function-field
algebra on the native separable closure. Equality of the two resulting
geometric points compares their original groups. The finite-base marking
and each original representative survive that comparison. Separately,
the proved equality of arithmetic kernels changes the common constant
closure marking to its native Frobenius degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open EtaleFundamentalGroups LocalClassFieldTheory ClassFormation

namespace AnabelianGeometry.FiniteField

universe u

/-- The constant-field algebra induced by the original source field inclusion. -/
@[instance_reducible] def sourceConstantAlgebra
    {k F : Type u} [Field k] [Field F] [Algebra k F] :
    Algebra k (SeparableClosure F) :=
  ((algebraMap F (SeparableClosure F)).comp (algebraMap k F)).toAlgebra

variable {F : Type u} [Field F] {U : Scheme.{u}} [IsIntegral U]
  (p : Spec (.of F) ⟶ U) [IsDominant p] [IsPreimmersion p]

local notation "Ω" => SeparableClosure F
local notation "s" => ξ F Ω ≫ p
local notation "t" => U.genericExtensionMorphism Ω

/-- The original pointed groups under the actual equality of geometric
points, with the coefficient algebra supplied by the original source. -/
def sourceGenericPointGroupEquiv :
    let _ : Algebra U.functionField Ω := genericFieldSourceClosureAlgebra p Ω
    let _ : IsSepClosure U.functionField Ω := genericFieldSourceClosure_isSepClosure p Ω
    π₁ᵉᵗ(s) ≃ₜ* π₁ᵉᵗ(t) := by
  intro sourceAlgebra sourceClosure
  exact continuousConjAut (eqToIso (congrArg fiber (genericFieldSourceClosure_point p Ω)))

variable (k κ : Type u) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  (f : U ⟶ Spec (.of k))

local notation "πs" => arithmeticFundamentalGroupHom k κ f s
local notation "πt" => arithmeticFundamentalGroupHom k κ f t
local notation "T" => sourceGenericPointGroupEquiv p

/-- The actual point comparison preserves the original finite-field
arithmetic label. Its original conjugator lies in an abelian Galois group. -/
theorem sourceGenericPointGroupEquiv_arithmetic (g : π₁ᵉᵗ(s)) :
    let _ : Algebra U.functionField Ω := genericFieldSourceClosureAlgebra p Ω
    let _ : IsSepClosure U.functionField Ω := genericFieldSourceClosure_isSepClosure p Ω
    πt (T g) = πs g := by
  intro sourceAlgebra sourceClosure
  have : IsSepClosed κ := IsSepClosure.sep_closed k
  obtain ⟨a, ha⟩ := ArithmeticIsomorphisms.arithmeticFundamentalGroupHom_fiberIso_conjugate
    k κ f s t (eqToIso (congrArg fiber (genericFieldSourceClosure_point p Ω)))
  exact (ha g).trans
    (GaloisCohomology.galois_conjugation_eq_of_finite_base k κ a (πs g))

/-- The actual original geometric kernels correspond under the same
point comparison. -/
theorem sourceGenericPointGroupEquiv_geometricKernel :
    let _ : Algebra U.functionField Ω := genericFieldSourceClosureAlgebra p Ω
    let _ : IsSepClosure U.functionField Ω := genericFieldSourceClosure_isSepClosure p Ω
    (πs).toMonoidHom.ker.map (T).toMonoidHom = (πt).toMonoidHom.ker := by
  intro sourceAlgebra sourceClosure
  apply Subgroup.ext
  intro g
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (sourceGenericPointGroupEquiv_arithmetic p k κ f a).trans ha
  · intro hg
    refine ⟨(T).symm g, ?_, (T).apply_symm_apply g⟩
    have h := sourceGenericPointGroupEquiv_arithmetic p k κ f ((T).symm g)
    rw [(T).apply_symm_apply] at h
    exact h.symm.trans hg

/-- The original mixed quotients under the actual generic-point comparison. -/
def sourceGenericPointMixedEquiv (sigma : Set ℕ) :
    let _ : Algebra U.functionField Ω := genericFieldSourceClosureAlgebra p Ω
    let _ : IsSepClosure U.functionField Ω := genericFieldSourceClosure_isSepClosure p Ω
    ArithmeticQuotient sigma (πs).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (πt).toMonoidHom.ker := by
  intro sourceAlgebra sourceClosure
  exact arithmeticCongr sigma (πs).toMonoidHom.ker (πt).toMonoidHom.ker T
    (sourceGenericPointGroupEquiv_geometricKernel p k κ f)

/-- The mixed comparison retains the specified original arithmetic label. -/
theorem sourceGenericPointMixedEquiv_over_base (sigma : Set ℕ)
    (x : ArithmeticQuotient sigma (πs).toMonoidHom.ker) :
    let _ : Algebra U.functionField Ω := genericFieldSourceClosureAlgebra p Ω
    let _ : IsSepClosure U.functionField Ω := genericFieldSourceClosure_isSepClosure p Ω
    arithmeticProjection sigma πt (sourceGenericPointMixedEquiv p k κ f sigma x) =
      arithmeticProjection sigma πs x := by
  intro sourceAlgebra sourceClosure
  exact arithmeticCongr_over_base sigma πs πt T
    (sourceGenericPointGroupEquiv_geometricKernel p k κ f)
    (sourceGenericPointGroupEquiv_arithmetic p k κ f) x

/-- The full first quotients under the same original point comparison. -/
def sourceGenericPointFirstEquiv :
    let _ : Algebra U.functionField Ω := genericFieldSourceClosureAlgebra p Ω
    let _ : IsSepClosure U.functionField Ω := genericFieldSourceClosure_isSepClosure p Ω
    ArithmeticFirstQuotient (πs).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (πt).toMonoidHom.ker := by
  intro sourceAlgebra sourceClosure
  exact arithmeticFirstCongr (πs).toMonoidHom.ker (πt).toMonoidHom.ker T
    (sourceGenericPointGroupEquiv_geometricKernel p k κ f)

/-- Every original first representative retains its original point image. -/
theorem sourceGenericPointFirstEquiv_mk (g : π₁ᵉᵗ(s)) :
    let _ : Algebra U.functionField Ω := genericFieldSourceClosureAlgebra p Ω
    let _ : IsSepClosure U.functionField Ω := genericFieldSourceClosure_isSepClosure p Ω
    sourceGenericPointFirstEquiv p k κ f (arithmeticFirstMk (πs).toMonoidHom.ker g) =
      arithmeticFirstMk (πt).toMonoidHom.ker (T g) := by
  intro sourceAlgebra sourceClosure
  rfl

/-- The actual mixed and full first comparisons commute. -/
theorem sourceGenericPointMixedEquiv_firstProjection (sigma : Set ℕ)
    (x : ArithmeticQuotient sigma (πs).toMonoidHom.ker) :
    let _ : Algebra U.functionField Ω := genericFieldSourceClosureAlgebra p Ω
    let _ : IsSepClosure U.functionField Ω := genericFieldSourceClosure_isSepClosure p Ω
    firstProjection (πt).toMonoidHom.ker sigma
        (sourceGenericPointMixedEquiv p k κ f sigma x) =
      sourceGenericPointFirstEquiv p k κ f
        (firstProjection (πs).toMonoidHom.ker sigma x) := by
  intro sourceAlgebra sourceClosure
  exact arithmeticCongr_firstProjection sigma (πs).toMonoidHom.ker (πt).toMonoidHom.ker T
    (sourceGenericPointGroupEquiv_geometricKernel p k κ f) x

/-- Subgroup images use the original source inclusion followed by the
same actual generic-point comparison. -/
theorem sourceGenericPointFirstEquiv_subgroup (H : Subgroup π₁ᵉᵗ(s)) :
    let _ : Algebra U.functionField Ω := genericFieldSourceClosureAlgebra p Ω
    let _ : IsSepClosure U.functionField Ω := genericFieldSourceClosure_isSepClosure p Ω
    (H.map (arithmeticFirstMk (πs).toMonoidHom.ker).toMonoidHom).map
        (sourceGenericPointFirstEquiv p k κ f).toMonoidHom =
      H.map ((arithmeticFirstMk (πt).toMonoidHom.ker).toMonoidHom.comp (T).toMonoidHom) := by
  intro sourceAlgebra sourceClosure
  rw [Subgroup.map_map]
  rfl

variable [Algebra k F] [IsNormalIntegral U]
  (hp : p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k F)))

local notation "d" => originalArithmeticDegree k F Ω f p

include hp in
omit [IsIntegral U] [IsDominant p] [IsPreimmersion p] [Finite k] [IsNormalIntegral U] in
private theorem sourceBase :
    let _ : Algebra k Ω := sourceConstantAlgebra (k := k) (F := F)
    let _ : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
    s ≫ f = ξ k Ω := by
  intro constantAlgebra constantTower
  rw [Category.assoc, hp]
  rw [← Spec.map_comp]
  rfl

include hp in
/-- The original degree and common-closure markings have the same actual
geometric kernel for the supplied generic field. -/
theorem genericSourceArithmeticDegree_ker_commonClosure :
    let _ : Algebra k Ω := sourceConstantAlgebra (k := k) (F := F)
    let _ : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
    (d).toMonoidHom.ker = (πs).toMonoidHom.ker := by
  intro constantAlgebra constantTower
  exact originalArithmeticDegree_ker_commonClosure k F Ω f p κ (sourceBase p k f hp)

/-- The first quotient in the native degree coordinate, using only the
proved equality of its original geometric kernel. -/
def genericSourceDegreeFirstEquiv :
    let _ : Algebra k Ω := sourceConstantAlgebra (k := k) (F := F)
    let _ : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
    ArithmeticFirstQuotient (πs).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (d).toMonoidHom.ker := by
  intro constantAlgebra constantTower
  exact Inertia.FieldSourceDegreeCore.firstEquiv k F Ω κ f p hp

/-- The native degree relabeling fixes every original source representative. -/
theorem genericSourceDegreeFirstEquiv_mk (g : π₁ᵉᵗ(s)) :
    let _ : Algebra k Ω := sourceConstantAlgebra (k := k) (F := F)
    let _ : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
    genericSourceDegreeFirstEquiv p k κ f hp
        (arithmeticFirstMk (πs).toMonoidHom.ker g) =
      arithmeticFirstMk (d).toMonoidHom.ker g := by
  intro constantAlgebra constantTower
  exact Inertia.FieldSourceDegreeCore.firstEquiv_mk k F Ω κ f p hp g

/-- The original arithmetic label is unchanged when measured in the
canonical Frobenius degree coordinate. -/
theorem genericSourceDegreeFirstEquiv_over_base
    (g : ArithmeticFirstQuotient (πs).toMonoidHom.ker) :
    let _ : Algebra k Ω := sourceConstantAlgebra (k := k) (F := F)
    let _ : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
    let _ : Fintype k := Fintype.ofFinite k
    arithmeticFirstProjection d (genericSourceDegreeFirstEquiv p k κ f hp g) =
      residueAbsoluteDegreeIn k κ (arithmeticFirstProjection πs g) := by
  intro constantAlgebra constantTower hk
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticFirstKernel (πs).toMonoidHom.ker) g
  have hmk := genericSourceDegreeFirstEquiv_mk p k κ f hp a
  have hdegree := congrArg (fun h : π₁ᵉᵗ(s) →ₜ* ZHatMul => h a)
    (originalArithmeticDegree_eq_commonClosure k F Ω f p κ (sourceBase p k f hp))
  exact (congrArg (arithmeticFirstProjection d) hmk).trans
    ((arithmeticFirstProjection_apply_mk d a).trans
      (hdegree.trans (congrArg (residueAbsoluteDegreeIn k κ)
        (arithmeticFirstProjection_apply_mk πs a)).symm))

end AnabelianGeometry.FiniteField
