/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.KernelCoordinateReduction
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.FiniteHopfEtaleSection
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.HenselianConstantQuotient

/-! # Torsion reduction through the Henselian finite constant quotient -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra WithConv
open scoped TensorProduct FiniteGroupFunctions

namespace GoodReductionJacobian.ConstantQuotientTateReduction

universe u

section Construction

variable (R H : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R H] [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)]

/-- The lifted constant quotient has the original closed points as its labels. -/
theorem exists_constantResidueQuotient :
    let k := IsLocalRing.ResidueField R
    let P := WithConv ((k ⊗[R] H) →ₐ[k] k)
    let : Fintype P :=
      @Fintype.ofFinite P (HopfAlgebra.finite_convolutionRationalPoints k (k ⊗[R] H))
    let : CoalgebraStruct R (P → R) := (FiniteGroupFunctions.instBialgebra R P).toCoalgebraStruct
    ∃ q : (P → R) →ₐc[R] H,
      ∀ (x : P) (a : P → R), x (1 ⊗ₜ[R] q a) = algebraMap R k (a x) := by
  intro k P points constantCoalgebra
  let : CoalgebraStruct k (P → k) := (FiniteGroupFunctions.instBialgebra k P).toCoalgebraStruct
  obtain ⟨s, hs⟩ := HopfAlgebra.exists_bialgHom_rationalPointEvaluation_section k (k ⊗[R] H)
  obtain ⟨q, hq⟩ := HopfAlgebra.HenselianConstantQuotient.exists_bialgHom_lift_of_baseChange
    (IsLocalRing.maximalIdeal R) s
  refine ⟨q, fun x a => ?_⟩
  let b := HopfAlgebra.HenselianConstantQuotient.functionReduction
    (IsLocalRing.maximalIdeal R) a
  calc
    x (1 ⊗ₜ[R] q a) = x (s b) := congrArg x.ofConv (hq a)
    _ = algebraMap R k (a x) := congrFun (hs b) x

end Construction

private theorem exists_smallFieldPoint {k L A : Type u} [Field k] [IsAlgClosed k]
    [Field L] [Algebra k L] [CommRing A] [Algebra k A] [Module.Finite k A]
    (x : A →ₐ[k] L) : ∃ y : A →ₐ[k] k, (Algebra.ofId k L).comp y = x := by
  have : Module.Finite k x.range :=
    Module.Finite.of_surjective x.rangeRestrict.toLinearMap x.rangeRestrict_surjective
  let e : k ≃ₐ[k] x.range := AlgEquiv.ofBijective (Algebra.ofId k x.range)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp x.rangeRestrict, AlgHom.ext fun a => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (x.rangeRestrict a))

section PointComparison

variable {R H Ω : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R H] [Field Ω] (V : ValuationSubring Ω)
  [Algebra R V] [Algebra R Ω] [IsScalarTower R V Ω]
  [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
  [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]

local notation "k" => IsLocalRing.ResidueField R
local notation "ℓ" => IsLocalRing.ResidueField V
local notation "P" => WithConv ((k ⊗[R] H) →ₐ[k] k)

/-- The actual integral lift gives a point of the closed kernel via its existing
scalar-extension equivalence. Algebraic closedness makes the label a `k`-point. -/
theorem exists_reductionLabel [IsAlgClosed k] (φ : WithConv (H →ₐ[R] Ω)) :
    ∃ x : P, ∀ a : H, algebraMap k ℓ (x (1 ⊗ₜ[R] a)) =
      IsLocalRing.residue V (SchemeTheory.integralPointLift R V Ω H φ.ofConv a) := by
  let r := IsScalarTower.toAlgHom R V ℓ
  let φV := SchemeTheory.integralPointLift R V Ω H φ.ofConv
  let e := HopfAlgebra.scalarExtensionPointsEquiv R k H ℓ
  let z := e.symm (toConv (r.comp φV))
  obtain ⟨x, hx⟩ := exists_smallFieldPoint z.ofConv
  refine ⟨toConv x, fun a => ?_⟩
  calc
    algebraMap k ℓ (x (1 ⊗ₜ[R] a)) = z (1 ⊗ₜ[R] a) := AlgHom.congr_fun hx _
    _ = e z a := (HopfAlgebra.scalarExtensionPointsEquiv_apply R k H ℓ z a).symm
    _ = IsLocalRing.residue V (φV a) :=
      congrArg (fun y : WithConv (H →ₐ[R] ℓ) => y a) (e.apply_symm_apply _)

/-- The geometric generic point of the quotient evaluates at the label of its
actual valuation reduction. -/
theorem genericConstantQuotient_eval_reductionLabel [Finite (WithConv ((k ⊗[R] H) →ₐ[k] k))]
    (q : (P → R) →ₐ[R] H)
    (hq : ∀ (x : P) (a : P → R), x (1 ⊗ₜ[R] q a) = algebraMap R k (a x))
    (φ : WithConv (H →ₐ[R] Ω)) (x : P)
    (hx : ∀ a : H, algebraMap k ℓ (x (1 ⊗ₜ[R] a)) =
      IsLocalRing.residue V (SchemeTheory.integralPointLift R V Ω H φ.ofConv a)) :
    φ.ofConv.comp q = FiniteGroupFunctions.evalHom (S := Ω) R P x := by
  classical
  let : Fintype P := Fintype.ofFinite P
  let φV := SchemeTheory.integralPointLift R V Ω H φ.ofConv
  let f := φV.comp q
  let g := FiniteGroupFunctions.evalHom (S := V) R P x
  have hres (a : P → R) : IsLocalRing.residue V (f a) = IsLocalRing.residue V (g a) := by
    refine (hx (q a)).symm.trans ?_
    rw [hq]
    change algebraMap k ℓ (algebraMap R k (a x)) =
      (IsScalarTower.toAlgHom R V ℓ) (algebraMap R V (a x))
    rw [← IsScalarTower.algebraMap_apply R k ℓ]
    exact ((IsScalarTower.toAlgHom R V ℓ).commutes (a x)).symm
  have hfg : f = g := by
    apply AlgHom.toLinearMap_injective
    apply (Pi.basisFun R P).ext
    intro y
    rw [Pi.basisFun_apply]
    let e : P → R := Pi.single y 1
    have hIdem : IsIdempotentElem e := (CompleteOrthogonalIdempotents.single
      (fun _ : P => R)).idem y
    change f e = g e
    exact IsIdempotentElem.eq_of_quotient_eq_of_le_jacobson (IsLocalRing.maximalIdeal V)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) (hIdem.map f) (hIdem.map g) (hres e)
  apply AlgHom.ext
  intro a
  have ha := AlgHom.congr_fun hfg a
  change φV (q a) = algebraMap R V (a x) at ha
  change φ (q a) = algebraMap R Ω (a x)
  rw [← SchemeTheory.integralPointLift_evaluation R V Ω H φ.ofConv (q a), ha,
    ← IsScalarTower.algebraMap_apply R V Ω]

variable {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} [IsProper f]
  (G : GoodReductionJacobian.RelativeGroupLaw R f) (hc : G.IsCommutative) (n : ℕ+)

open GoodReductionJacobian.RelativeGroupLaw in
/-- A closed quotient label corresponds to the existing specialization of the
original torsion point under the natural kernel-coordinate comparison. -/
theorem reductionLabel_eq_valuationTorsionSpecialization
    (E : ∀ (T : Type u) [CommRing T] [Algebra R T],
      Additive (WithConv (H →ₐ[R] T)) ≃+ ProCGroups.torsionLevel (G.AlgPoints hc T) n)
    (hE : ∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (σ : T →ₐ[R] T') (φ : WithConv (H →ₐ[R] T)),
      (E T' (Additive.ofMul (WithConv.toConv (σ.comp φ.ofConv)))).val =
        AlgPoints.map σ (E T (Additive.ofMul φ)).val)
    (φ : WithConv (H →ₐ[R] Ω)) (x : P)
    (hx : ∀ a : H, algebraMap k ℓ (x (1 ⊗ₜ[R] a)) =
      IsLocalRing.residue V (SchemeTheory.integralPointLift R V Ω H φ.ofConv a)) :
    AlgPoints.map (IsScalarTower.toAlgHom R k ℓ)
        (E k (Additive.ofMul (HopfAlgebra.scalarExtensionPointsEquiv R k H k x))).val =
      valuationSpecialization V G hc (E Ω (Additive.ofMul φ)).val := by
  let i := IsScalarTower.toAlgHom R V Ω
  let r := IsScalarTower.toAlgHom R V ℓ
  let s := IsScalarTower.toAlgHom R k ℓ
  let φV := SchemeTheory.integralPointLift R V Ω H φ.ofConv
  let a := HopfAlgebra.scalarExtensionPointsEquiv R k H k x
  have hi : i.comp φV = φ.ofConv := AlgHom.ext fun b =>
    SchemeTheory.integralPointLift_evaluation R V Ω H φ.ofConv b
  have hr : s.comp a.ofConv = r.comp φV := AlgHom.ext hx
  have h₀ := hE k ℓ s a
  have h₁ := hE V ℓ r (toConv φV)
  have h₂ := hE V Ω i (toConv φV)
  rw [hr] at h₀
  rw [hi, toConv_ofConv] at h₂
  rw [← h₀, h₁, h₂, valuationSpecialization_map]

end PointComparison

end GoodReductionJacobian.ConstantQuotientTateReduction
