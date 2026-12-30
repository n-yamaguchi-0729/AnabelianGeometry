/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.CoherentBaseChange
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Cech data on two charts

This file defines algebraic chart covers and their section modules, the Cech difference,
its kernel and cokernel, and their comparison maps under scalar extension. It also defines
two-term models whose kernel and cokernel comparisons remain bijective after base change.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u v w

namespace TwoChartCech

/-- R-algebra data for two charts and their overlap. -/
structure Cover (R : Type u) [CommRing R] where
  /-- The ring assigned to the first chart. -/
  A0 : Type v
  /-- The ring assigned to the second chart. -/
  A1 : Type v
  /-- The ring assigned to the overlap of the two charts. -/
  A01 : Type v
  /-- The commutative ring structure on the first chart ring. -/
  [A0_commRing : CommRing A0]
  /-- The base ring algebra structure on the first chart ring. -/
  [A0_algebra : Algebra R A0]
  /-- The commutative ring structure on the second chart ring. -/
  [A1_commRing : CommRing A1]
  /-- The base ring algebra structure on the second chart ring. -/
  [A1_algebra : Algebra R A1]
  /-- The commutative ring structure on the overlap ring. -/
  [A01_commRing : CommRing A01]
  /-- The base ring algebra structure on the overlap ring. -/
  [A01_algebra : Algebra R A01]
  /-- Restriction from the first chart ring to the overlap ring. -/
  ρ0 : A0 →ₐ[R] A01
  /-- Restriction from the second chart ring to the overlap ring. -/
  ρ1 : A1 →ₐ[R] A01

attribute [instance] Cover.A0_commRing Cover.A0_algebra Cover.A1_commRing Cover.A1_algebra
  Cover.A01_commRing Cover.A01_algebra

/-- Modules on two charts and their overlap, with scalar compatible restriction maps. -/
structure Sections {R : Type u} [CommRing R] (𝒰 : Cover.{u, v} R) where
  /-- The module of sections on the first chart. -/
  M0 : Type w
  /-- The module of sections on the second chart. -/
  M1 : Type w
  /-- The module of sections on the overlap. -/
  M01 : Type w
  /-- The additive commutative group structure on the first chart sections. -/
  [M0_addCommGroup : AddCommGroup M0]
  /-- The action of the first chart ring on its section module. -/
  [M0_moduleA : Module 𝒰.A0 M0]
  /-- The base ring module structure on the first chart sections. -/
  [M0_module : Module R M0]
  /-- Compatibility of the base ring and first chart scalar actions. -/
  [M0_tower : IsScalarTower R 𝒰.A0 M0]
  /-- The additive commutative group structure on the second chart sections. -/
  [M1_addCommGroup : AddCommGroup M1]
  /-- The action of the second chart ring on its section module. -/
  [M1_moduleA : Module 𝒰.A1 M1]
  /-- The base ring module structure on the second chart sections. -/
  [M1_module : Module R M1]
  /-- Compatibility of the base ring and second chart scalar actions. -/
  [M1_tower : IsScalarTower R 𝒰.A1 M1]
  /-- The additive commutative group structure on the overlap sections. -/
  [M01_addCommGroup : AddCommGroup M01]
  /-- The action of the overlap ring on its section module. -/
  [M01_moduleA : Module 𝒰.A01 M01]
  /-- The base ring module structure on the overlap sections. -/
  [M01_module : Module R M01]
  /-- Compatibility of the base ring and overlap scalar actions. -/
  [M01_tower : IsScalarTower R 𝒰.A01 M01]
  /-- The base ring linear restriction from the first chart to the overlap. -/
  r0 : M0 →ₗ[R] M01
  /-- The base ring linear restriction from the second chart to the overlap. -/
  r1 : M1 →ₗ[R] M01
  /-- The first restriction transports chart scalars through `ρ0`. -/
  r0_smul : ∀ (a : 𝒰.A0) (m : M0), r0 (a • m) = 𝒰.ρ0 a • r0 m
  /-- The second restriction transports chart scalars through `ρ1`. -/
  r1_smul : ∀ (a : 𝒰.A1) (m : M1), r1 (a • m) = 𝒰.ρ1 a • r1 m

attribute [instance] Sections.M0_addCommGroup Sections.M0_moduleA Sections.M0_module
  Sections.M0_tower Sections.M1_addCommGroup Sections.M1_moduleA Sections.M1_module
  Sections.M1_tower Sections.M01_addCommGroup Sections.M01_moduleA Sections.M01_module
  Sections.M01_tower

namespace Sections

variable {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R} (S : Sections.{u, v, w} 𝒰)

/-- The Cech difference sending a pair of sections to `r1 s.2 - r0 s.1`. -/
def cechDiff : S.M0 × S.M1 →ₗ[R] S.M01 := (-S.r0).coprod S.r1

theorem cechDiff_apply (s : S.M0 × S.M1) : S.cechDiff s = S.r1 s.2 - S.r0 s.1 := by
  change -S.r0 s.1 + S.r1 s.2 = _
  rw [sub_eq_neg_add]

/-- Compatible pairs of chart sections, forming the kernel of the Cech difference. -/
abbrev H0 : Submodule R (S.M0 × S.M1) := LinearMap.ker S.cechDiff

theorem mem_H0_iff (s : S.M0 × S.M1) : s ∈ S.H0 ↔ S.r0 s.1 = S.r1 s.2 := by
  rw [LinearMap.mem_ker, cechDiff_apply, sub_eq_zero, eq_comm]

/-- Overlap sections modulo the image of the Cech difference. -/
abbrev H1 : Type w := S.M01 ⧸ LinearMap.range S.cechDiff

end Sections

namespace Cover

variable {R : Type u} [CommRing R] (𝒰 : Cover.{u, v} R)

/-- The second leg can be weighted by an arbitrary overlap section.
Invertibility is needed only for interpreting the weight as gluing data. -/
@[reducible] def weighted (a : 𝒰.A01) : Sections.{u, v, v} 𝒰 where
  M0 := 𝒰.A0
  M1 := 𝒰.A1
  M01 := 𝒰.A01
  r0 := 𝒰.ρ0.toLinearMap
  r1 := a • 𝒰.ρ1.toLinearMap
  r0_smul b x := map_mul 𝒰.ρ0 b x
  r1_smul b x := by
    change a * 𝒰.ρ1 (b * x) = 𝒰.ρ1 b * (a * 𝒰.ρ1 x)
    rw [map_mul, mul_left_comm]

/-- Glue by multiplication by the given unit on the second chart. -/
@[reducible] def lineBundle (t : 𝒰.A01ˣ) : Sections.{u, v, v} 𝒰 :=
  𝒰.weighted t.val

@[simp] theorem lineBundle_r0_apply (t : 𝒰.A01ˣ) (p : 𝒰.A0) : (𝒰.lineBundle t).r0 p = 𝒰.ρ0 p := rfl
@[simp] theorem lineBundle_r1_apply (t : 𝒰.A01ˣ) (p : 𝒰.A1) :
    (𝒰.lineBundle t).r1 p = (t : 𝒰.A01) * 𝒰.ρ1 p := rfl

theorem mem_H0_lineBundle_iff (t : 𝒰.A01ˣ) (p : 𝒰.A0 × 𝒰.A1) :
    p ∈ (𝒰.lineBundle t).H0 ↔ 𝒰.ρ0 p.1 = (t : 𝒰.A01) * 𝒰.ρ1 p.2 :=
  (𝒰.lineBundle t).mem_H0_iff p

/-- The two chart section datum with transition unit equal to one. -/
abbrev structureSheaf : Sections.{u, v, v} 𝒰 := 𝒰.lineBundle 1

theorem mem_H0_structureSheaf_iff (p : 𝒰.A0 × 𝒰.A1) :
    p ∈ 𝒰.structureSheaf.H0 ↔ 𝒰.ρ0 p.1 = 𝒰.ρ1 p.2 := by
  rw [mem_H0_lineBundle_iff, Units.val_one, one_mul]

end Cover

section Dock

variable {R : Type u} [CommRing R]
variable {C0 : Type v} {C1 : Type v} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]

/-- The natural map from the tensor product of a kernel to the kernel of the map after extending
scalars. -/
def kerBaseChangeHom (d : C0 →ₗ[R] C1) (A : Type w) [CommRing A] [Algebra R A] :
    A ⊗[R] (LinearMap.ker d) →ₗ[A] LinearMap.ker (d.baseChange A) :=
  CoherentBaseChange.extendCycles d A

theorem kerBaseChangeHom_apply_coe (d : C0 →ₗ[R] C1) (A : Type w) [CommRing A] [Algebra R A]
    (x : A ⊗[R] (LinearMap.ker d)) :
    (kerBaseChangeHom d A x : A ⊗[R] C0) = (LinearMap.ker d).subtype.baseChange A x :=
  rfl

/-- The map on kernels induced by a commuting square of linear maps. -/
def kerMap {K0 : Type v} {K1 : Type v} [AddCommGroup K0] [Module R K0] [AddCommGroup K1]
    [Module R K1] (dK : K0 →ₗ[R] K1) (d : C0 →ₗ[R] C1) (ι0 : K0 →ₗ[R] C0) (ι1 : K1 →ₗ[R] C1)
    (comm : d ∘ₗ ι0 = ι1 ∘ₗ dK) : LinearMap.ker dK →ₗ[R] LinearMap.ker d :=
  (ι0 ∘ₗ (LinearMap.ker dK).subtype).codRestrict _ fun x =>
    LinearMap.mem_ker.mpr <| (LinearMap.congr_fun comm x.val).trans
      ((congrArg ι1 (LinearMap.mem_ker.mp x.property)).trans (map_zero ι1))

/-- The map on cokernels induced by a commuting square of linear maps. -/
def cokerMap {K0 : Type v} {K1 : Type v} [AddCommGroup K0] [Module R K0] [AddCommGroup K1]
    [Module R K1] (dK : K0 →ₗ[R] K1) (d : C0 →ₗ[R] C1) (ι0 : K0 →ₗ[R] C0) (ι1 : K1 →ₗ[R] C1)
    (comm : d ∘ₗ ι0 = ι1 ∘ₗ dK) : (K1 ⧸ LinearMap.range dK) →ₗ[R] (C1 ⧸ LinearMap.range d) :=
  Submodule.mapQ _ _ ι1 fun _ ⟨x, hx⟩ =>
    ⟨ι0 x, (LinearMap.congr_fun comm x).trans (congrArg ι1 hx)⟩

/-- The induced map on kernels after extending scalars to `A`. -/
def kerMapBaseChange {K0 : Type v} {K1 : Type v} [AddCommGroup K0] [Module R K0] [AddCommGroup K1]
    [Module R K1] (dK : K0 →ₗ[R] K1) (d : C0 →ₗ[R] C1) (ι0 : K0 →ₗ[R] C0) (ι1 : K1 →ₗ[R] C1)
    (comm : d ∘ₗ ι0 = ι1 ∘ₗ dK) (A : Type w) [CommRing A] [Algebra R A] :
    LinearMap.ker (dK.baseChange A) →ₗ[A] LinearMap.ker (d.baseChange A) :=
  kerMap (dK.baseChange A) (d.baseChange A) (ι0.baseChange A) (ι1.baseChange A)
    (by rw [← LinearMap.baseChange_comp, comm, LinearMap.baseChange_comp])

/-- Use the inverse unitor so that the membership test only involves pure tensors. -/
private def kerBaseChangeSelf (f : C0 →ₗ[R] C1) :
    LinearMap.ker (f.baseChange R) ≃ LinearMap.ker f := by
  apply Equiv.symm
  refine (TensorProduct.lid R C0).symm.toEquiv.subtypeEquiv fun x => ?_
  change x ∈ LinearMap.ker f ↔ (TensorProduct.lid R C0).symm x ∈ LinearMap.ker (f.baseChange R)
  rw [LinearMap.mem_ker, LinearMap.mem_ker, TensorProduct.lid_symm_apply, LinearMap.baseChange_tmul]
  exact ⟨fun h => by rw [h, TensorProduct.tmul_zero], fun h => by
    simpa only [TensorProduct.lid_tmul, one_smul, map_zero] using
      congrArg (TensorProduct.lid R C1) h⟩

section KernelComparison

variable {K0 K1 : Type v} [AddCommGroup K0] [Module R K0] [AddCommGroup K1] [Module R K1]
  (dK : K0 →ₗ[R] K1) (d : C0 →ₗ[R] C1) (ι0 : K0 →ₗ[R] C0) (ι1 : K1 →ₗ[R] C1)
  (comm : d ∘ₗ ι0 = ι1 ∘ₗ dK)

/-- A bijective map on kernels after extending scalars to the base ring was already bijective. -/
theorem kerMap_bijective_of_baseChange_self
    (h : Function.Bijective (kerMapBaseChange dK d ι0 ι1 comm R)) :
    Function.Bijective (kerMap dK d ι0 ι1 comm) := by
  let eK := kerBaseChangeSelf dK
  let eC := kerBaseChangeSelf d
  have hmap : (kerMap dK d ι0 ι1 comm : LinearMap.ker dK → LinearMap.ker d) =
      eC ∘ (kerMapBaseChange dK d ι0 ι1 comm R) ∘ eK.symm := by
    funext x
    apply Subtype.ext
    change ι0 x.val = TensorProduct.lid R C0 (ι0.baseChange R ((TensorProduct.lid R K0).symm x.val))
    rw [TensorProduct.lid_symm_apply, LinearMap.baseChange_tmul, TensorProduct.lid_tmul, one_smul]
  rw [hmap]
  exact eC.bijective.comp (h.comp eK.symm.bijective)

/-- Maps on kernels commute with the canonical comparison for scalar extension. -/
theorem kerMapBaseChange_kerBaseChangeHom (A : Type w) [CommRing A] [Algebra R A]
    (x : A ⊗[R] LinearMap.ker dK) :
    kerMapBaseChange dK d ι0 ι1 comm A (kerBaseChangeHom dK A x) =
      kerBaseChangeHom d A ((kerMap dK d ι0 ι1 comm).baseChange A x) := by
  apply Subtype.ext
  have h : ι0 ∘ₗ (LinearMap.ker dK).subtype =
      (LinearMap.ker d).subtype ∘ₗ kerMap dK d ι0 ι1 comm := rfl
  simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply] using! LinearMap.congr_fun
    (congrArg (fun m : LinearMap.ker dK →ₗ[R] C0 => m.baseChange A) h) x

/-- Bijective maps to a second kernel carry the base-change property to that kernel. -/
theorem bijective_kerBaseChangeHom_of_transfer (A : Type w) [CommRing A] [Algebra R A]
    (hK : Function.Bijective (kerBaseChangeHom dK A))
    (hBC : Function.Bijective (kerMapBaseChange dK d ι0 ι1 comm A))
    (hMap : Function.Bijective (kerMap dK d ι0 ι1 comm)) :
    Function.Bijective (kerBaseChangeHom d A) := by
  let e := (LinearEquiv.ofBijective (kerMap dK d ι0 ι1 comm) hMap).baseChange R A _ _
  have hs : (kerBaseChangeHom d A : _ → _) ∘ e =
      (kerMapBaseChange dK d ι0 ι1 comm A : _ → _) ∘ kerBaseChangeHom dK A :=
    funext fun x => (kerMapBaseChange_kerBaseChangeHom dK d ι0 ι1 comm A x).symm
  apply (Function.Bijective.of_comp_iff _ e.bijective).mp
  rw [hs]
  exact hBC.comp hK

end KernelComparison

/-- The induced map on cokernels after extending scalars to `A`. -/
def cokerMapBaseChange {K0 : Type v} {K1 : Type v} [AddCommGroup K0] [Module R K0] [AddCommGroup K1]
    [Module R K1] (dK : K0 →ₗ[R] K1) (d : C0 →ₗ[R] C1) (ι0 : K0 →ₗ[R] C0) (ι1 : K1 →ₗ[R] C1)
    (comm : d ∘ₗ ι0 = ι1 ∘ₗ dK) (A : Type w) [CommRing A] [Algebra R A] :
    ((A ⊗[R] K1) ⧸ LinearMap.range (dK.baseChange A)) →ₗ[A]
      ((A ⊗[R] C1) ⧸ LinearMap.range (d.baseChange A)) :=
  cokerMap (dK.baseChange A) (d.baseChange A) (ι0.baseChange A) (ι1.baseChange A)
    (by rw [← LinearMap.baseChange_comp, comm, LinearMap.baseChange_comp])

/-- A model with two terms whose comparison with `d` is bijective on kernels and cokernels after
every base change. -/
structure GrothendieckComplex (d : C0 →ₗ[R] C1) where
  /-- The model two-term complex. -/
  G : CoherentBaseChange.TwoTermComplex.{u, v} R
  /-- The degree zero comparison from the model complex to `C0`. -/
  ι0 : G.C0 →ₗ[R] C0
  /-- The degree one comparison from the model complex to `C1`. -/
  ι1 : G.C1 →ₗ[R] C1
  /-- The comparison maps commute with the two differentials. -/
  comm : d ∘ₗ ι0 = ι1 ∘ₗ G.d
  /-- The kernel comparison is bijective after every base change. -/
  bijective_kerMap : ∀ (A : Type u) [CommRing A] [Algebra R A],
    Function.Bijective (kerMapBaseChange G.d d ι0 ι1 comm A)
  /-- The cokernel comparison is bijective after every base change. -/
  bijective_cokerMap : ∀ (A : Type u) [CommRing A] [Algebra R A],
    Function.Bijective (cokerMapBaseChange G.d d ι0 ι1 comm A)

end Dock

/-- The literal kernel comparison is bijective after flat base change. -/
theorem kerBaseChangeHom_bijective_of_flat {R : Type u} [CommRing R] {C0 C1 : Type u}
    [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    (d : C0 →ₗ[R] C1) (A : Type u) [CommRing A] [Algebra R A] [Module.Flat R A] :
    Function.Bijective (kerBaseChangeHom d A) := by
  have h : ⇑(kerBaseChangeHom d A) = ⇑(LinearMap.tensorKerEquiv A A d) := by
    funext x
    apply Subtype.ext
    rw [kerBaseChangeHom_apply_coe, LinearMap.tensorKerEquiv_apply, LinearMap.tensorKer_coe,
      LinearMap.baseChange_eq_lTensor]
  rw [h]
  exact (LinearMap.tensorKerEquiv A A d).bijective

private def kerTowerEquiv {R : Type u} [CommRing R] {C0 C1 : Type u}
    [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    (d : C0 →ₗ[R] C1) (S T : Type u) [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] :
    LinearMap.ker ((d.baseChange S).baseChange T) ≃ₗ[T] LinearMap.ker (d.baseChange T) := by
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T C0
  refine e.ofSubmodules _ _ ?_
  rw [LinearMap.baseChange_baseChange, LinearEquiv.ker_comp, LinearMap.ker_comp,
    Submodule.map_comap_eq_of_surjective e.surjective]

/-- Cancel the intermediate tensor product on the actual kernel after two extensions. -/
theorem nonempty_kerBaseChangeTowerEquiv
    {R : Type u} [CommRing R] {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1]
      [Module R C1]
    (d : C0 →ₗ[R] C1) (S T : Type u) [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
      [Algebra S T]
    [IsScalarTower R S T] :
    ∃ e : LinearMap.ker ((d.baseChange S).baseChange T) ≃ₗ[T] LinearMap.ker (d.baseChange T),
      ∀ z, (e z : T ⊗[R] C0) = TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T C0 z :=
  ⟨kerTowerEquiv d S T, fun _ => rfl⟩

/-- A flat first extension lets the kernel comparison be checked after the second extension. -/
theorem kerBaseChangeHom_bijective_of_flat_stage
    {R : Type u} [CommRing R] {C0 C1 : Type u}
    [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    (d : C0 →ₗ[R] C1) (S T : Type u) [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] [Module.Flat R S]
    (h : Function.Bijective (kerBaseChangeHom (d.baseChange S) T)) :
    Function.Bijective (kerBaseChangeHom d T) := by
  let i := (LinearMap.ker d).subtype
  let iS := (LinearMap.ker (d.baseChange S)).subtype
  let eS := LinearEquiv.ofBijective (kerBaseChangeHom d S) (kerBaseChangeHom_bijective_of_flat d S)
  let eST := eS.baseChange S T _ _
  let eT := LinearEquiv.ofBijective (kerBaseChangeHom (d.baseChange S) T) h
  let e₀ := TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T (LinearMap.ker d)
  let e₁ := TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T C0
  let eK := kerTowerEquiv d S T
  have hi : iS ∘ₗ kerBaseChangeHom d S = i.baseChange S := rfl
  have hiT : iS.baseChange T ∘ₗ (kerBaseChangeHom d S).baseChange T =
      (i.baseChange S).baseChange T := by
    rw [← LinearMap.baseChange_comp, hi]
  have hcomp : (kerBaseChangeHom d T : _ → _) ∘ e₀ = eK ∘ eT ∘ eST := by
    funext x
    apply Subtype.ext
    change i.baseChange T (e₀ x) = e₁ ((iS.baseChange T ∘ₗ (kerBaseChangeHom d S).baseChange T) x)
    rw [hiT, LinearMap.baseChange_baseChange (A := S) (B := T)]
    change i.baseChange T (e₀ x) = e₁ (e₁.symm (i.baseChange T (e₀ x)))
    rw [e₁.apply_symm_apply]
  apply (Function.Bijective.of_comp_iff _ e₀.bijective).mp
  rw [hcomp]
  exact eK.bijective.comp (eT.bijective.comp eST.bijective)

/-- Extending a field preserves the dimension of the base-changed kernel. -/
theorem finrank_ker_baseChange_eq_of_field_extension
    {R : Type u} [CommRing R] {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1]
      [Module R C1]
    (d : C0 →ₗ[R] C1) (K L : Type u) [Field K] [Field L] [Algebra R K] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] :
    Module.finrank K (LinearMap.ker (d.baseChange K)) = Module.finrank L (LinearMap.ker
      (d.baseChange L)) := by
  let comparison := LinearEquiv.ofBijective (kerBaseChangeHom (d.baseChange K) L)
    (kerBaseChangeHom_bijective_of_flat (d.baseChange K) L)
  let e := comparison.trans (kerTowerEquiv d K L)
  let : Module.Free K (LinearMap.ker (d.baseChange K)) :=
    Module.Free.of_divisionRing K (LinearMap.ker (d.baseChange K))
  rw [← e.finrank_eq, Module.finrank_baseChange]

/-- The two chart cover with every ring equal to `R` and both restriction maps equal to the
identity. -/
def Cover.trivial (R : Type u) [CommRing R] : Cover.{u, u} R where
  A0 := R
  A1 := R
  A01 := R
  ρ0 := AlgHom.id R R
  ρ1 := AlgHom.id R R

/-- The section datum of `N0` and `N1` restricting into `N01` by inclusion. -/
@[reducible] def Sections.ofSubmodules {R : Type u} [CommRing R] {F : Type v}
    [AddCommGroup F] [Module R F]
    (N0 N1 N01 : Submodule R F) (h0 : N0 ≤ N01) (h1 : N1 ≤ N01) :
    Sections.{u, u, v} (Cover.trivial R) :=
  letI : Module (Cover.trivial R).A0 N0 := inferInstanceAs (Module R N0)
  letI : Module (Cover.trivial R).A1 N1 := inferInstanceAs (Module R N1)
  letI : Module (Cover.trivial R).A01 N01 := inferInstanceAs (Module R N01)
  haveI : IsScalarTower R (Cover.trivial R).A0 N0 := ⟨fun a b m => mul_smul (a : R) (b : R) m⟩
  haveI : IsScalarTower R (Cover.trivial R).A1 N1 := ⟨fun a b m => mul_smul (a : R) (b : R) m⟩
  haveI : IsScalarTower R (Cover.trivial R).A01 N01 := ⟨fun a b m => mul_smul (a : R) (b : R) m⟩
  { M0 := N0
    M1 := N1
    M01 := N01
    r0 := Submodule.inclusion h0
    r1 := Submodule.inclusion h1
    r0_smul := fun _ _ => rfl
    r1_smul := fun _ _ => rfl }

theorem Sections.mem_H0_ofSubmodules_iff {R : Type u} [CommRing R] {F : Type v} [AddCommGroup F]
    [Module R F] (N0 N1 N01 : Submodule R F) (h0 : N0 ≤ N01) (h1 : N1 ≤ N01) (p : N0 × N1) :
    p ∈ (Sections.ofSubmodules N0 N1 N01 h0 h1).H0 ↔ (p.1 : F) = p.2 :=
  ((Sections.ofSubmodules N0 N1 N01 h0 h1).mem_H0_iff p).trans
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

end TwoChartCech

end
