/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.KernelCoordinateReduction
public import Nyll.AbelianVarieties.Reduction.PadicReductionFactor
public import Nyll.AbelianVarieties.Tate.AlgebraicPoints
public import Nyll.AbelianVarieties.Tate.FiniteFlatKernelCoordinates
public import Nyll.AbelianVarieties.Tate.InvariantLevelCharacters
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.InvariantConstantReduction
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.ScalarExtensionEtale
public import Mathlib.Algebra.Group.Equiv.TypeTags

/-! # Descent of invariant Tate functionals over a mixed-characteristic DVR -/

@[expose] public section

open AlgebraicGeometry CategoryTheory NeronModelInfra WithConv
open scoped TensorProduct

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R K Ω : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
variable [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
variable [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] [IsGalois K Ω]
variable [Algebra R Ω] [IsScalarTower R K Ω]
variable (V : ValuationSubring Ω) [Algebra R V] [IsScalarTower R V Ω]
variable [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
variable [IsLocalHom (algebraMap R V)]
variable {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} [IsProper f]
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (p : ℕ) [Fact p.Prime]

local notation "PointGroup" => G.AlgPoints hc Ω

omit [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] [IsProper f] in
private theorem surjective_torsionProjection (hA : AbelianSchemePropertyBundle R f) (n : ℕ) :
    Function.Surjective (TateModule.torsionProjection (p := p) (M := PointGroup) n) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R Ω))
  let GΩ := G.baseChange i
  have hcΩ : GΩ.IsCommutative := IsCommutative.baseChange i hc
  have hAΩ : AbelianSchemePropertyBundle Ω (baseChangeStr i f) := hA.baseChange_of_field i
  have : Smooth (baseChangeStr i f) := hAΩ.smooth
  obtain ⟨g, hg⟩ := GΩ.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  let : SmoothOfRelativeDimension g (baseChangeStr i f) := hg
  let E : GΩ.AlgPoints hcΩ Ω ≃+ PointGroup :=
    algPointsBaseChangeEquiv G hc GΩ hcΩ (fun _ _ _ ↦ rfl)
  have hcard (j : ℕ) :
      Nat.card (Submodule.torsionBy ℤ PointGroup ((p ^ j : ℕ) : ℤ)) = (p ^ j) ^ (2 * g) := by
    let e : Submodule.torsionBy ℤ (GΩ.AlgPoints hcΩ Ω) ((p ^ j : ℕ) : ℤ) ≃
        Submodule.torsionBy ℤ PointGroup ((p ^ j : ℕ) : ℤ) :=
      E.toEquiv.subtypeEquiv fun x ↦ by
        change ((p ^ j : ℕ) : ℤ) • x = 0 ↔ ((p ^ j : ℕ) : ℤ) • E x = 0
        rw [← map_zsmul E, map_eq_zero_iff E E.injective]
    rw [← Nat.card_congr e]
    exact GΩ.natCard_algPoints_torsionBy hcΩ hAΩ g (p ^ j)
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  intro a
  obtain ⟨x, hx⟩ := TateModule.exists_proj_eq_of_mem_torsionBy p (2 * g) hcard n a.val a.property
  exact ⟨x, Subtype.ext hx⟩

/-- For an abelian scheme over a mixed-characteristic DVR, a p-adic linear
functional fixed by the absolute Galois group of the fraction field descends
uniquely along the actual reduction map on Tate modules. -/
theorem valuationTateFunctional_factors_of_galoisInvariant
    (hA : AbelianSchemePropertyBundle R f) (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (F : TateModule p PointGroup →ₗ[ℤ_[p]] ℤ_[p])
    (hF : ∀ (σ : Ω ≃ₐ[K] Ω) (x : TateModule p PointGroup),
      F (TateModule.rep p PointGroup (Ω ≃ₐ[R] Ω) (σ.restrictScalars R) x) = F x) :
    ∃! F' : TateModule p (G.AlgPoints hc (IsLocalRing.ResidueField V)) →ₗ[ℤ_[p]] ℤ_[p],
      F'.comp (valuationTateSpecialization V G hc p) = F := by
  classical
  let rG : (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[R] Ω) := AlgEquiv.restrictScalarsHom R
  let : DistribMulAction (Ω ≃ₐ[K] Ω) PointGroup := DistribMulAction.compHom PointGroup rG
  have hFix (σ : Ω ≃ₐ[K] Ω) (x : TateModule p PointGroup) :
      F (TateModule.rep p PointGroup (Ω ≃ₐ[K] Ω) σ x) = F x := hF σ x
  let e := (IsDiscreteValuationRing.addVal R (p : R)).toNat
  refine PadicInt.existsUnique_linearFactor_of_uniform_torsion
    (valuationTateSpecialization V G hc p) (valuationTateSpecialization_surjective V G hc hA p)
    F e ?_
  intro x hx n
  have hPN : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  let n₀ : ℕ+ := ⟨p ^ n, Nat.pos_of_ne_zero hPN⟩
  obtain ⟨χ, hχproj, hχinv⟩ := TateModule.exists_invariant_padic_character_at_level
    n (surjective_torsionProjection G hc p hA n) F hFix
  obtain ⟨H, hRing, hHopf, hFin, hFlat, E, hE⟩ :=
    exists_finiteFlatHopf_torsionLevelComparison G hc hA n₀
  let : CommRing H := hRing
  let : HopfAlgebra R H := hHopf
  let : Module.Finite R H := hFin
  let : Module.Flat R H := hFlat
  let : Algebra.Etale K (K ⊗[R] H) := HopfAlgebra.etale_scalarExtension_of_finite_of_charZero R K H
  let t : ProCGroups.torsionLevel PointGroup n₀ ≃+
      Submodule.torsionBy ℤ PointGroup ((p ^ n : ℕ) : ℤ) :=
    { toEquiv := Equiv.subtypeEquivRight (fun a ↦ by
        change (p ^ n : ℕ) • a = 0 ↔ ((p ^ n : ℕ) : ℤ) • a = 0
        rw [natCast_zsmul])
      map_add' := fun _ _ ↦ rfl }
  let x₀ := t.symm (TateModule.torsionProjection n x)
  let φ := (E Ω).symm x₀ |>.toMul
  have hEφ : E Ω (Additive.ofMul φ) = x₀ := (E Ω).apply_symm_apply x₀
  have hφpow : φ ^ (p ^ n) = 1 := by
    apply Additive.ofMul.injective
    apply (E Ω).injective
    change E Ω ((p ^ n) • Additive.ofMul φ) = E Ω 0
    rw [map_nsmul, hEφ, map_zero]
    exact Subtype.ext x₀.property
  have hx₀ : valuationSpecialization V G hc x₀.val = 0 := by
    have hx' := congrArg (fun y : TateModule p (G.AlgPoints hc (IsLocalRing.ResidueField V)) ↦
      (y : ℕ → G.AlgPoints hc (IsLocalRing.ResidueField V)) n) (LinearMap.mem_ker.mp hx)
    exact hx'
  let s := HopfAlgebra.scalarExtensionPointsEquiv R K H Ω
  let ψ : WithConv ((K ⊗[R] H) →ₐ[K] Ω) →* Multiplicative (ZMod (p ^ n)) :=
    (AddMonoidHom.toMultiplicative (χ.comp (t.toAddMonoidHom.comp (E Ω).toAddMonoidHom))).comp
      s.toMonoidHom
  have hψ (σ : Ω ≃ₐ[K] Ω) (y : (K ⊗[R] H) →ₐ[K] Ω) :
      ψ (toConv (σ.toAlgHom.comp y)) = ψ (toConv y) := by
    change Multiplicative.ofAdd (χ (t (E Ω (Additive.ofMul (s (toConv (σ.toAlgHom.comp y))))))) =
      Multiplicative.ofAdd (χ (t (E Ω (Additive.ofMul (s (toConv y))))))
    apply congrArg Multiplicative.ofAdd
    apply hχinv σ
    have hs : s (toConv (σ.toAlgHom.comp y)) =
        toConv (((σ.restrictScalars R).toAlgHom).comp (s (toConv y)).ofConv) := by
      apply WithConv.ofConv_injective
      apply AlgHom.ext
      intro b
      rfl
    rw [hs]
    exact hE Ω Ω (σ.restrictScalars R).toAlgHom (s (toConv y))
  let j : R →ₐ[R] V := Algebra.ofId R V
  let : IsLocalHom j.toRingHom := inferInstanceAs (IsLocalHom (algebraMap R V))
  have hRed (b : H) : IsLocalRing.residue V (SchemeTheory.integralPointLift R V Ω H φ.ofConv b) =
      IsLocalRing.residue V (j (Bialgebra.counitAlgHom R H b)) := by
    apply kernelCoordinate_residue_eq_counit V G hc n₀ E hE φ _ b
    rw [hEφ]
    exact hx₀
  have hBound := HopfAlgebra.pow_ramification_eq_one_for_invariant_constantCharacter p
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp j
    (fun r ↦ (IsScalarTower.algebraMap_apply R V Ω r).symm) ψ hψ φ hRed hφpow
  have hsum := congrArg Multiplicative.toAdd hBound
  change (p ^ e) • χ (t (E Ω (Additive.ofMul (s (s.symm φ))))) = 0 at hsum
  rw [s.apply_symm_apply, hEφ, t.apply_symm_apply, hχproj] at hsum
  exact hsum

end GoodReductionJacobian.RelativeGroupLaw
