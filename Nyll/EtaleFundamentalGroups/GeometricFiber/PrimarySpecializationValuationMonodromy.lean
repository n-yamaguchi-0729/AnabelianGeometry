/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.ConstantQuotientTateReduction
public import Nyll.AbelianVarieties.Tate.KernelPointComparison
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.AlgebraicPointsBaseChange
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianUnitTateFamilies
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericMultiplicationFactorCover
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PrimarySpecializationMonodromy

/-! # Valuation reduction of the actual generic multiplication monodromy -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale GoodReductionJacobian NeronModelInfra WithConv
open GoodReductionJacobian.ConstantQuotientTateReduction
open scoped TensorProduct FiniteGroupFunctions

universe u

namespace GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

variable {R Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω]
  {J : Scheme.{u}} {f : J ⟶ Spec (.of R)}
  (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (n : ℕ+)

local notation "η" => Spec.algebraMap R Ω
local notation "Gη" => RelativeGroupLaw.baseChange (Spec.algebraMap R Ω) G
local notation "hcη" => IsCommutative.baseChange (Spec.algebraMap R Ω) hc
local notation "genericBasePoint" => 𝟙 (Spec (CommRingCat.of Ω))
local notation "xη" => Subtype.val (RelativeGroupLaw.one Gη genericBasePoint)

/-- The multiplication index with its specified invertibility proof. -/
def primaryUnitIndex {Ω : Type u} [Field Ω] (n : ℕ+)
    (hn : IsUnit ((n : ℕ) : Ω)) : unitIndices Ω := ⟨n, hn⟩

/-- On a geometric generic fibre, retain the same torsion point on the
original group scheme by the literal coefficient projection. -/
def genericTorsionToOriginal
    (t : ProCGroups.torsionLevel (RelativeGroupLaw.AlgPoints Gη hcη Ω) n) :
    ProCGroups.torsionLevel (G.AlgPoints hc Ω) n := by
  let E := G.algPointsBaseChangeEquiv hc Gη hcη (fun _ _ _ => rfl)
  refine ⟨E t.val, ?_⟩
  have ht : (n : ℕ) • t.val = 0 := t.property
  change (n : ℕ) • E t.val = 0
  rw [← map_nsmul, ht, map_zero]

/-- The original affine Hopf point comparisons yield the additive torsion
comparison while retaining the same geometric points and scalar maps. -/
theorem exists_originalTorsionCoordinateComparison
    {B : Type u} [CommRing B] [HopfAlgebra R B]
    (EB : G.schemeKer n ≅ Spec (.of B))
    (points : ∀ (T : Type u) [CommRing T] [Algebra R T],
      WithConv (B →ₐ[R] T) ≃ SchemeHomOver (Spec.algebraMap R T) (G.schemeKerStr n))
    (hPoint : ∀ (T : Type u) [CommRing T] [Algebra R T] (φ : WithConv (B →ₐ[R] T)),
      (points T φ).val ≫ EB.hom = Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom))
    (hMul : ∀ (T : Type u) [CommRing T] [Algebra R T] (φ ψ : WithConv (B →ₐ[R] T)),
      points T (φ * ψ) = (G.schemeKerLaw hc n).mul (Spec.algebraMap R T) (points T φ) (points T ψ))
    (hNat : ∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (a : T →ₐ[R] T') (φ : WithConv (B →ₐ[R] T)),
      (points T' (WithConv.toConv (a.comp φ.ofConv))).val =
        Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (points T φ).val) :
    ∃ E : ∀ (T : Type u) [CommRing T] [Algebra R T],
      Additive (WithConv (B →ₐ[R] T)) ≃+ ProCGroups.torsionLevel (G.AlgPoints hc T) n,
      (∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
        (a : T →ₐ[R] T') (φ : WithConv (B →ₐ[R] T)),
        (E T' (Additive.ofMul (WithConv.toConv (a.comp φ.ofConv)))).val =
          AlgPoints.map a (E T (Additive.ofMul φ)).val) ∧
      ∀ (T : Type u) [CommRing T] [Algebra R T] (φ : WithConv (B →ₐ[R] T)),
        (G.torsionLevelEquivAlgSchemeKerPoints hc T n (E T (Additive.ofMul φ))).val ≫ EB.hom =
          Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom) := by
  let L := G.schemeKerLaw hc n
  let hL : L.IsCommutative := IsCommutative.schemeKerLaw G hc n
  let m (T : Type u) [CommRing T] [Algebra R T] :
      Additive (WithConv (B →ₐ[R] T)) ≃+ L.AlgPoints hL T :=
    { toEquiv := (points T).trans AlgPoints.equivPoint.symm
      map_add' := fun x y => AlgPoints.toPoint_injective (hMul T x.toMul y.toMul) }
  let E (T : Type u) [CommRing T] [Algebra R T] :
      Additive (WithConv (B →ₐ[R] T)) ≃+ ProCGroups.torsionLevel (G.AlgPoints hc T) n :=
    (m T).trans (G.torsionLevelEquivKernelAlgPoints hc T n).symm
  have hEq (T : Type u) [CommRing T] [Algebra R T] (φ : WithConv (B →ₐ[R] T)) :
      G.torsionLevelEquivAlgSchemeKerPoints hc T n (E T (Additive.ofMul φ)) = points T φ := by
    have heq := (G.torsionLevelEquivKernelAlgPoints hc T n).apply_symm_apply
      (m T (Additive.ofMul φ))
    exact congrArg AlgPoints.toPoint heq
  refine ⟨E, ?_, ?_⟩
  · intro T T' _ _ _ _ a φ
    let x := E T (Additive.ofMul φ)
    let y : ProCGroups.torsionLevel (G.AlgPoints hc T') n := ⟨AlgPoints.map a x.val, by
      change (n : ℕ) • AlgPoints.map a x.val = 0
      have hx : (n : ℕ) • x.val = 0 := x.property
      rw [← map_nsmul, hx, map_zero]⟩
    have hy : E T' (Additive.ofMul (WithConv.toConv (a.comp φ.ofConv))) = y := by
      apply (G.torsionLevelEquivAlgSchemeKerPoints hc T' n).injective
      apply Subtype.ext
      rw [hEq, G.torsionLevelEquivAlgSchemeKerPoints_map hc a n x y rfl]
      change (points T' (WithConv.toConv (a.comp φ.ofConv))).val =
        Spec.map (CommRingCat.ofHom a.toRingHom) ≫
          (G.torsionLevelEquivAlgSchemeKerPoints hc T n (E T (Additive.ofMul φ))).val
      rw [hEq]
      exact hNat T T' a φ
    exact congrArg Subtype.val hy
  · intro T _ _ φ
    rw [hEq]
    exact hPoint T φ

local instance [IsProper f] : IsProper (baseChangeStr η f) :=
  inferInstanceAs (IsProper (pullback.snd f η))

local instance [Smooth f] : Smooth (baseChangeStr η f) :=
  inferInstanceAs (Smooth (pullback.snd f η))

section CompleteLocal

variable [IsLocalRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [IsProper f] [Smooth f] [IsSepClosed Ω]
  (V : ValuationSubring Ω) [Algebra R V] [IsScalarTower R V Ω]
  [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
  [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  {B : Type u} [CommRing B] [HopfAlgebra R B] [Module.Finite R B]

local notation "k" => IsLocalRing.ResidueField R
local notation "ℓ" => IsLocalRing.ResidueField V
local notation "P" => WithConv ((k ⊗[R] B) →ₐ[k] k)

/-- A generic fundamental-group element in the actual specialization kernel
has trivial valuation reduction on the original torsion coordinate. -/
theorem valuationSpecialization_unitMonodromy_eq_zero_of_properSpecialization_eq_one
    (hn : IsUnit ((n : ℕ) : Ω)) :
    let : Fintype P :=
      @Fintype.ofFinite P (HopfAlgebra.finite_convolutionRationalPoints k (k ⊗[R] B))
    let : Bialgebra R (P → R) := FiniteGroupFunctions.instBialgebra R P
    ∀ (EB : G.schemeKer n ≅ Spec (.of B)) (hEB : EB.hom ≫ Spec.algebraMap R B = G.schemeKerStr n)
    (χ : (P → R) →ₐc[R] B)
    (_hχ : ∀ (p : P) (u : P → R), p (1 ⊗ₜ[R] χ u) = algebraMap R k (u p))
    (_D : G.ConstantMultiplicationFactor n (Spec.algebraMap R (P → R))
      (G.schemeKerConstantMap n EB hEB (χ : (P → R) →ₐ[R] B)).val)
    (E : ∀ (T : Type u) [CommRing T] [Algebra R T],
      Additive (WithConv (B →ₐ[R] T)) ≃+ ProCGroups.torsionLevel (G.AlgPoints hc T) n)
    (_hE : ∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (a : T →ₐ[R] T') (φ : WithConv (B →ₐ[R] T)),
      (E T' (Additive.ofMul (WithConv.toConv (a.comp φ.ofConv)))).val =
        AlgPoints.map a (E T (Additive.ofMul φ)).val)
    (_hPoint : ∀ φ : WithConv (B →ₐ[R] Ω),
      (G.torsionLevelEquivAlgSchemeKerPoints hc Ω n (E Ω (Additive.ofMul φ))).val ≫ EB.hom =
        Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom))
    {L Ωs : Type u} [Field L] [IsSepClosed L] [Field Ωs]
    (s : Spec (.of L) ⟶ Spec (.of R)) (ι : k →+* L)
    (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (xs : Spec (.of Ωs) ⟶ pullback f s)
    (path : fiber (xη ≫ pullback.fst f η) ≅ fiber (xs ≫ pullback.fst f s))
    (γ : π₁ᵉᵗ(xη))
    (_ : properCompleteGeometricSpecializationHom R f s ι hs η xη xs path γ = 1),
    valuationSpecialization V G hc
      (genericTorsionToOriginal G hc n (monodromy Gη hcη (primaryUnitIndex n hn) γ)).val = 0 := by
  intro _ _ EB hEB χ hχ D E hE hPoint L Ωs _ _ _ s ι hs xs path γ hγ
  let jη := primaryUnitIndex n hn
  let W := cover Gη hcη jη
  let β := D.genericCoverMap η hc hn
  let z₀ := unit Gη hcη jη
  let z₁ := γ.asIso.hom.app W z₀
  let τ (z : (fiber xη).obj W) := genericTorsionToOriginal G hc n (fiberEquivTorsion Gη hcη jη z)
  let φ (z : (fiber xη).obj W) : WithConv (B →ₐ[R] Ω) := ((E Ω).symm (τ z)).toMul
  have hφ (z : (fiber xη).obj W) : E Ω (Additive.ofMul (φ z)) = τ z :=
    (E Ω).apply_symm_apply (τ z)
  let K (z : (fiber xη).obj W) :=
    (ConstantMultiplicationFactor.genericKernelPoint (G := G) η hc hn genericBasePoint z).val
  have hOriginal (z : (fiber xη).obj W) : K z ≫ EB.hom =
        Spec.map (CommRingCat.ofHom (φ z).ofConv.toRingHom) := by
    let kpt := G.torsionLevelEquivAlgSchemeKerPoints hc Ω n (τ z)
    have hk : K z = kpt.val := by
      apply ConstantMultiplicationFactor.genericKernelPoint_eq_of_projections
        (G := G) η hc hn genericBasePoint z kpt.val
      · exact (G.torsionLevelEquivAlgSchemeKerPoints_comp_fst hc Ω n (τ z)).trans
          ((G.algPointsBaseChangeEquiv_toPoint hc Gη hcη (fun _ _ _ => rfl)
            (fiberEquivTorsion Gη hcη jη z).val).trans
            (congrArg (· ≫ pullback.fst f η) (fiberEquivTorsion_toPoint Gη hcη jη z)))
      · exact kpt.property.trans (Category.id_comp η).symm
    have hp := hPoint (φ z)
    rw [hφ z] at hp
    exact (congrArg (· ≫ EB.hom) hk).trans hp
  have hlabel (z : (fiber xη).obj W) (p : P) (hp : ∀ u : P → R,
      (φ z) (χ u) = algebraMap R Ω (u p)) :
      (fiber xη).map β z = D.genericConstantLabelPoint η genericBasePoint p := by
    apply D.genericCoverMap_point_eq_label η hc hn genericBasePoint z p
    have he := ConstantMultiplicationFactor.point_eval_unitIso G (n : ℕ) EB hEB
      (χ : (P → R) →ₐ[R] B) D
      (ConstantMultiplicationFactor.genericKernelPoint (G := G) η hc hn genericBasePoint z).val
      (φ z).ofConv (hOriginal z) p hp
    exact he.trans (congrArg (· ≫ Spec.map (CommRingCat.ofHom
      (Pi.evalAlgHom R (fun _ : P => R) p).toRingHom)) (Category.id_comp η).symm)
  have hτ0 : τ z₀ = 0 := by
    have h0 : fiberEquivTorsion Gη hcη jη z₀ = 0 :=
      (fiberEquivTorsion Gη hcη jη).apply_symm_apply 0
    let eη := G.algPointsBaseChangeEquiv hc Gη hcη (fun _ _ _ => rfl)
    apply Subtype.ext
    change eη (fiberEquivTorsion Gη hcη jη z₀).val = 0
    exact (congrArg eη (congrArg Subtype.val h0)).trans (map_zero eη)
  have hφ0 : φ z₀ = 1 := congrArg Additive.toMul ((E Ω).injective
    ((hφ z₀).trans (hτ0.trans (map_zero (E Ω)).symm)))
  have hlabel0 : (fiber xη).map β z₀ = D.genericConstantLabelPoint η genericBasePoint 1 := by
    apply hlabel z₀ 1
    intro u
    have hε := AlgHom.congr_fun (BialgHom.counitAlgHom_comp χ) u
    change Coalgebra.counit (R := R) (χ u) = Coalgebra.counit (R := R) u at hε
    rw [hφ0, AlgHom.convOne_apply, hε, FiniteGroupFunctions.counit_apply]
  obtain ⟨p, hp⟩ := exists_reductionLabel V (φ z₁)
  have heval := genericConstantQuotient_eval_reductionLabel V (χ : (P → R) →ₐ[R] B)
    hχ (φ z₁) p hp
  have hlabel1 := hlabel z₁ p (fun u => AlgHom.congr_fun heval u)
  have hfix : (fiber xη).map β z₁ = (fiber xη).map β z₀ :=
    properCompleteGeometricSpecialization_kernel_fixes_cover_image R f s ι hs η xη xs path
      D.totalCover β γ z₀ hγ
  have hp1 : p = 1 := (D.genericConstantLabelPoint_injective η genericBasePoint)
    (hlabel1.symm.trans (hfix.trans hlabel0))
  have hred := reductionLabel_eq_valuationTorsionSpecialization V G hc n E hE (φ z₁) p hp
  have hred0 :
      (E k (Additive.ofMul (HopfAlgebra.scalarExtensionPointsEquiv R k B k p))).val = 0 := by
    rw [hp1, map_one]
    exact congrArg Subtype.val (map_zero (E k))
  rw [hφ z₁] at hred
  change valuationSpecialization V G hc (τ z₁).val = 0
  exact hred.symm.trans ((congrArg (AlgPoints.map (IsScalarTower.toAlgHom R k ℓ)) hred0).trans
    (map_zero (AlgPoints.map (IsScalarTower.toAlgHom R k ℓ))))

end CompleteLocal

section PrimePower

variable [IsProper f] [Smooth f] [IsSepClosed Ω]
  (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : Ω))

/-- The genuine multiplication index `p^m` on the geometric generic fibre. -/
def primePowerUnitIndex (m : ℕ) : unitIndices Ω :=
  primaryUnitIndex ⟨p ^ m, pow_pos (Fact.out : p.Prime).pos m⟩ (by
    change IsUnit ((p ^ m : ℕ) : Ω)
    rw [Nat.cast_pow]
    exact hp.pow m)

/-- Read the genuine unit monodromy at the actual powers of `p`, with values
in the original group scheme via the literal generic-fibre projection. -/
def genericPrimePowerMonodromy (γ : π₁ᵉᵗ(xη)) : TateModule p (G.AlgPoints hc Ω) := by
  let j (m : ℕ) := primePowerUnitIndex p hp m
  let τ (m : ℕ) := monodromy Gη hcη (j m) γ
  let E := G.algPointsBaseChangeEquiv hc Gη hcη (fun _ _ _ => rfl)
  refine ⟨fun m => E (τ m).val, ?_⟩
  intro m
  constructor
  · have hm : p ^ m • (τ m).val = 0 := (τ m).property
    rw [natCast_zsmul, ← map_nsmul, hm, map_zero]
  · have hj : j m * j 1 = j (m + 1) := by
      apply Subtype.ext
      apply Subtype.ext
      change p ^ m * p ^ 1 = p ^ (m + 1)
      rw [pow_one, pow_succ]
    have hm := congrArg Subtype.val (monodromy_compatible Gη hcη (j m) (j 1) γ)
    change p ^ 1 • (monodromy Gη hcη (j m * j 1) γ).val = (τ m).val at hm
    rw [pow_one, hj] at hm
    rw [natCast_zsmul, ← map_nsmul]
    exact congrArg E hm

/-- Every evaluated coordinate is the original torsion coordinate used in
the finite-level valuation comparison. -/
theorem genericPrimePowerMonodromy_coordinate (γ : π₁ᵉᵗ(xη)) (m : ℕ) :
    TateModule.proj p (G.AlgPoints hc Ω) m (genericPrimePowerMonodromy G hc p hp γ) =
      (genericTorsionToOriginal G hc (primePowerUnitIndex p hp m).val
        (monodromy Gη hcη (primePowerUnitIndex p hp m) γ)).val := rfl

variable (V : ValuationSubring Ω) [Algebra R V] [IsScalarTower R V Ω]
  [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]

/-- Apply the finite-level valuation conclusions to the actual Tate
specialization map, coordinate by coordinate. -/
theorem valuationTateSpecialization_genericPrimePowerMonodromy_eq_zero
    (γ : π₁ᵉᵗ(xη))
    (hlevels : ∀ m : ℕ, valuationSpecialization V G hc
      (genericTorsionToOriginal G hc (primePowerUnitIndex p hp m).val
        (monodromy Gη hcη (primePowerUnitIndex p hp m) γ)).val = 0) :
    valuationTateSpecialization V G hc p (genericPrimePowerMonodromy G hc p hp γ) = 0 := by
  apply Subtype.ext
  funext m
  exact hlevels m

end PrimePower

end GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
