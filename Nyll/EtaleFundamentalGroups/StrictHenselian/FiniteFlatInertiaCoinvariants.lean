/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkInertiaExtension
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.ValuationPointReduction
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.UnramifiedConstantCharacter
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.ScalarExtensionEtale
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Integral inertia coinvariants of finite flat group schemes

Over a DVR with odd uniformizer p, reduction identifies the inertia
coinvariants on geometric generic points with the geometric special points.
This includes finite flat kernels of multiplication by multiples of p.
-/

@[expose] public section

noncomputable section

open WithConv EtaleFundamentalGroups.StrictHenselian
open scoped TensorProduct

namespace HopfAlgebra

universe u v

/-- The inverse of an arbitrary algebra-valued point is the image of the
inverse universal point. The coefficient algebra needs no coalgebra structure. -/
@[instance_reducible]
def convolutionPointGroup {R A C : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
    [CommRing C] [Algebra R C] : Group (WithConv (A →ₐ[R] C)) where
  inv x := extendPoint x.ofConv (toConv (AlgHom.id R A))⁻¹
  inv_mul_cancel x := by
    have hx : extendPoint x.ofConv (toConv (AlgHom.id R A)) = x :=
      ofConv_injective (AlgHom.comp_id x.ofConv)
    change extendPoint x.ofConv (toConv (AlgHom.id R A))⁻¹ * x = 1
    exact (congrArg (fun z => extendPoint x.ofConv (toConv (AlgHom.id R A))⁻¹ * z) hx.symm).trans
      (by rw [← map_mul, inv_mul_cancel, map_one])

attribute [local instance] convolutionPointGroup

variable {R A Ω : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
variable [CommRing A] [HopfAlgebra R A] [Module.Finite R A] [Module.Flat R A]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
variable [Algebra R Ω] [IsScalarTower R K Ω]
variable (V : ValuationSubring Ω) [Algebra R V] [IsScalarTower R V Ω]
variable [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
variable [IsLocalHom (algebraMap R V)]
variable {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]

local notation "κ" => IsLocalRing.ResidueField V
local notation "P" => WithConv (A →ₐ[R] Ω)

/-- Every inertia-invariant finite character on the geometric generic fibre
vanishes on the full reduction kernel, including its p-primary part. -/
theorem eq_one_for_unramified_inertia_character
    (hp : p ≠ 2) (hun : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})
    {G : Type v} [Group G] [Finite G] (χ : P →* G)
    (hχ : ∀ (d : V.inertiaSubgroup K) (x : P),
      χ (extendPoint (((d : V.decompositionSubgroup K) : Ω ≃ₐ[K] Ω).restrictScalars R).toAlgHom x) =
        χ x)
    (x : P) (hx : valuationPointReduction V x = 1) : χ x = 1 := by
  obtain ⟨S, _, _, _, _, _, _, _, _, _, E, _, _, _, _, _, _, _, _, _, hi, hmax, hI⟩ :=
    exists_geometricStalk_inertia_extension R K Ω V
  let : Algebra ℤ_[p] S := ((algebraMap R S).comp (algebraMap ℤ_[p] R)).toAlgebra
  let : IsScalarTower ℤ_[p] R S := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  let : Module.IsTorsionFree ℤ_[p] S := Module.IsTorsionFree.trans R
  let : Algebra S κ := ((IsLocalRing.residue V).comp (algebraMap S V)).toAlgebra
  let : IsScalarTower S V κ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R S κ := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R V κ, IsScalarTower.algebraMap_apply R S V]
    rfl
  have hS : IsLocalRing.maximalIdeal S = Ideal.span {(p : S)} := by
    rw [← hmax, hun, Ideal.map_span, Set.image_singleton, map_natCast]
  let B := S ⊗[R] A
  let : Algebra.Etale E (E ⊗[S] B) := etale_scalarExtension_of_finite_of_charZero S E B
  let e := scalarExtensionPointsEquiv R S A Ω
  let ψ := χ.comp e.toMonoidHom
  have hψ (τ : Ω ≃ₐ[E] Ω) (y : WithConv (B →ₐ[S] Ω)) :
      ψ (extendPoint (τ.restrictScalars S).toAlgHom y) = ψ y := by
    obtain ⟨d, hd⟩ := hI τ
    have h := hχ d (e y)
    rw [hd] at h
    exact h
  let y := e.symm x
  have hy : valuationPointReduction V y = 1 := by
    apply (scalarExtensionPointsEquiv R S A κ).injective
    rw [← valuationPointReduction_scalarExtension, map_one]
    change valuationPointReduction V (e (e.symm x)) = 1
    rwa [e.apply_symm_apply]
  have hred (b : B) :
      IsLocalRing.residue V (SchemeTheory.integralPointLift S V Ω B y.ofConv b) =
        IsLocalRing.residue V (algebraMap S V (Bialgebra.counitAlgHom S B b)) :=
    DFunLike.congr_fun (congrArg WithConv.ofConv hy) b
  let : Finite (WithConv (B →ₐ[S] Ω)) := Finite.of_equiv _ (WithConv.equiv _).symm
  have hz := eq_one_for_unramified_invariant_character (K := E) hp hS ψ hψ y
    (isOfFinOrder_of_finite y) hred
  change χ (e (e.symm x)) = 1 at hz
  rwa [e.apply_symm_apply] at hz

/-- A finite flat group scheme over an unramified DVR of odd residue
characteristic has geometric special points equal to the inertia coinvariants
of its geometric generic points, by the original reduction map. -/
theorem exists_inertiaCoinvariantsEquiv_valuationPointReduction
    (hp : p ≠ 2) (hun : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)}) :
    let N := Subgroup.normalClosure {z : P | ∃ (d : V.inertiaSubgroup K) (x : P),
      extendPoint (((d : V.decompositionSubgroup K) : Ω ≃ₐ[K] Ω).restrictScalars R).toAlgHom x /
        x = z}
    ∃ e : P ⧸ N ≃* WithConv (A →ₐ[R] κ), ∀ x : P,
      e (QuotientGroup.mk' N x) = valuationPointReduction V x := by
  intro N
  let : Finite P := Finite.of_equiv _ (WithConv.equiv _).symm
  let red := valuationPointReduction (R := R) (A := A) V
  let q := QuotientGroup.mk' N
  have hN : N ≤ red.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨d, x, rfl⟩
    apply MonoidHom.mem_ker.mpr
    rw [map_div, div_eq_one]
    exact valuationPointReduction_inertia V K d.val d.property x
  have hq (d : V.inertiaSubgroup K) (x : P) :
      q (extendPoint (((d : V.decompositionSubgroup K) : Ω ≃ₐ[K] Ω).restrictScalars R).toAlgHom x) =
        q x := by
    apply div_eq_one.mp
    rw [← map_div]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨d, x, rfl⟩)
  have hker : N = red.ker := by
    refine le_antisymm hN ?_
    intro x hx
    apply (QuotientGroup.eq_one_iff (N := N) x).mp
    exact eq_one_for_unramified_inertia_character K V hp hun q hq x hx
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective red (valuationPointReduction_surjective V)),
    fun _ => rfl⟩

end HopfAlgebra
