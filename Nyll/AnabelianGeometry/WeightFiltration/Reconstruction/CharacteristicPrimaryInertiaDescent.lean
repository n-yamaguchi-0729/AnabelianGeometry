/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPrimaryTateLinear
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperAbelJacobiPrimaryQuotient
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.CharacteristicPrimaryLinearReduction
public import Nyll.AbelianVarieties.Reduction.StrictStalkInertiaTate
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimaryInertiaKernelCriterion

/-! # The actual characteristic-primary inertia comparison -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Tame GoodReductionJacobian NeronModelInfra
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open ProCGroups ProCGroups.Abelian
open AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.GeometricFundamentalGroup

universe u

attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong
attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

section Valuation

variable {R K : Type} [CommRing R] [IsDomain R] [HenselianLocalRing R]
  [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Field K] [IsSepClosed K] [CharZero K] [Algebra R K]
  {C J : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyConnected c]
  {j : J ⟶ Spec (.of R)} [IsProper j] [Smooth j] [GeometricallyConnected j]
  (G : RelativeGroupLaw R j) (hc : G.IsCommutative)
  (V : ValuationSubring K) [Algebra R V] [IsScalarTower R V K]
  [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
  [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  (mark : SchemeHomOver (𝟙 (Spec (.of R))) c)
  (aj : SchemeHomOver c j) (haj : mark.1 ≫ aj.1 = (G.one (𝟙 (Spec (.of R)))).1)
  (p : ℕ) [Fact p.Prime]

local notation "genericMark" => markedProperFiberPoint c mark (Spec.algebraMap R K)
local notation "genericUnit" => Subtype.val (RelativeGroupLaw.one
  (RelativeGroupLaw.baseChange (Spec.algebraMap R K) G) (𝟙 (Spec (CommRingCat.of K))))
local notation "genericAJ" => properFamilyFiberMap c j (Subtype.val aj) (Subtype.property aj)
  (Spec.algebraMap R K)

section Open

variable {Uη : Scheme} [IsIntegral Uη] [IsIntegral (Limits.pullback c (completeGenericBaseMap R K))]
  {L : Type} [Field L] [IsSepClosed L]
  (jη : Uη ⟶ Limits.pullback c (completeGenericBaseMap R K)) [IsOpenImmersion jη]
  (xη : Spec (.of L) ⟶ Uη) (yη : Spec (.of L) ⟶ Limits.pullback c (completeGenericBaseMap R K))
  (hη : xη ≫ jη = yη)

local notation "tameGenericGroup" => π₁ᵗ(pullback.snd c (completeGenericBaseMap R K), jη, xη)

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CharP k p]
  (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
  (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  {Uₛ : Scheme} [IsIntegral Uₛ] [IsNormalIntegral Uₛ] [IsLocallyNoetherian Uₛ]
  [IsNormalIntegral (Limits.pullback c (completeGenericBaseMap R K))]
  (M : CurveModel k F) [IsNormalIntegral M.C] (eₛ : M.C ≅ Limits.pullback c s)
  (jₛ : Uₛ ⟶ M.C) [IsOpenImmersion jₛ] [QuasiCompact jₛ] [QuasiSeparated jₛ]
  (yₛ : Spec (.of (SeparableClosure Uₛ.functionField)) ⟶ Limits.pullback c s)
  (hₛ : (characteristicPrimaryGenericPoint Uₛ ≫ jₛ) ≫ eₛ.hom = yₛ)
  (t : fiber (yη ≫ pullback.fst c (completeGenericBaseMap R K)) ≅ fiber (yₛ ≫ pullback.fst c s))

local notation "specialTameGroup" =>
  π₁ᵗ(M.toBase, jₛ, characteristicPrimaryGenericPoint Uₛ)

local notation "nativeLinear" => characteristicPrimarySpecializationLinear
  c p jη xη yη hη s ι hs M eₛ jₛ yₛ hₛ t

local notation "nativeSp" => characteristicPrimarySpecialization R c s ι hs
  (completeGenericBaseMap R K) jη xη M eₛ jₛ p yη yₛ hη hₛ t

section Inertia

variable {E : Type} [Field E] [Algebra R E] [IsFractionRing R E]
  [Algebra E K] [IsScalarTower R E K] [Algebra.IsAlgebraic E K] [IsAlgClosed K]
  [IsDiscreteValuationRing R] [CharZero R] [IsLocalHom (algebraMap R V)]

omit [IsDomain R] [HenselianLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAlgClosed (IsLocalRing.ResidueField R)]
  [IsSepClosed K] [CharZero K] [IsProper c] [GeometricallyConnected c] [IsSepClosed L]
  [IsNormalIntegral (Limits.pullback c (completeGenericBaseMap R K))]
  [IsAlgClosed K] [IsDiscreteValuationRing R] [CharZero R] in
/-- Equality on original representatives determines the linear maps. -/
private theorem tamePrimaryLinearMap_ext_on_mk
    {D : Type u} [AddCommGroup D] [Module ℤ_[p] D]
    (a b : Additive (AbelianProPQuotient p tameGenericGroup) →ₗ[ℤ_[p]] D)
    (h : ∀ γ : tameGenericGroup,
      a (Additive.ofMul (AbelianProPQuotient.mk p tameGenericGroup γ)) =
        b (Additive.ofMul (AbelianProPQuotient.mk p tameGenericGroup γ))) :
    a = b := by
  apply LinearMap.ext
  intro x
  obtain ⟨γ, hγ⟩ := AbelianProPQuotient.surjective_mk p tameGenericGroup x.toMul
  have hxγ : Additive.ofMul (AbelianProPQuotient.mk p tameGenericGroup γ) = x :=
    congrArg Additive.ofMul hγ
  exact (congrArg a hxγ).symm.trans ((h γ).trans (congrArg b hxγ))

/-- Apply the criterion to the actual specialization and valuation
reduction. Only the geometric inertia action and the boundary-kernel
calculation enter through their representative equations. -/
theorem characteristicPrimarySpecializationLinear_inertiaDescent_bijective
    (path : fiber yη ≅ fiber genericMark)
    (hA : AbelianSchemePropertyBundle R j) (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (ρ : Representation ℤ_[p] (V.inertiaSubgroup E)
      (Additive (AbelianProPQuotient p tameGenericGroup)))
    (A : Additive (AbelianProPQuotient p tameGenericGroup) →ₗ[ℤ_[p]]
      TateModule p (G.AlgPoints hc K))
    (hAsurj : Function.Surjective A)
    (hSrep : ∀ (d : V.inertiaSubgroup E) (γ : tameGenericGroup),
      nativeLinear (ρ d (Additive.ofMul (AbelianProPQuotient.mk p tameGenericGroup γ))) =
        nativeLinear (Additive.ofMul (AbelianProPQuotient.mk p tameGenericGroup γ)))
    (hArep : ∀ (d : V.inertiaSubgroup E) (γ : tameGenericGroup),
      A (ρ d (Additive.ofMul (AbelianProPQuotient.mk p tameGenericGroup γ))) =
        valuationInertiaTateRepresentation V G hc E p d
          (A (Additive.ofMul (AbelianProPQuotient.mk p tameGenericGroup γ))))
    (hBoundary : LinearMap.ker A ≤ LinearMap.ker (inertiaTorsionFreeProjection p ρ)) :
    let ajMap := @tameGenericMarkedAbelJacobiHom R K _ _ _ _ C J c _ j G mark aj haj
      Uη _ _ L _ _ jη _ xη yη hη path
    let _ : Module.IsTorsionFree ℤ_[p] (Additive (AbelianProPQuotient p specialTameGroup)) :=
      tame_abelianProP_padic_isTorsionFree p M jₛ
    (∀ γ : tameGenericGroup,
      A (Additive.ofMul (AbelianProPQuotient.mk p tameGenericGroup γ)) =
        (originalPrimePowerTateHom (Ω := K) G hc p (ajMap γ)).toAdd) →
    ∃ hInv : ∀ d, (nativeLinear).comp (ρ d) = nativeLinear,
      Function.Bijective (inertiaTorsionFreeDescent p ρ nativeLinear hInv) := by
  intro ajMap torsionFree hAcoord
  let : Module.IsTorsionFree ℤ_[p] (Additive (AbelianProPQuotient p specialTameGroup)) :=
    torsionFree
  let S := nativeLinear
  let T := valuationTateSpecialization V G hc p
  let σ := valuationInertiaTateRepresentation V G hc E p
  have hsInv (d : V.inertiaSubgroup E) : S.comp (ρ d) = S :=
    tamePrimaryLinearMap_ext_on_mk c p jη xη _ _ (hSrep d)
  have ha (d : V.inertiaSubgroup E) : A.comp (ρ d) = (σ d).comp A :=
    tamePrimaryLinearMap_ext_on_mk c p jη xη _ _ (hArep d)
  have hsSurj : Function.Surjective S := by
    intro y
    have hsp := characteristicPrimarySpecialization_surjective R c s ι hs
      (completeGenericBaseMap R K) jη xη M eₛ jₛ p yη yₛ hη hₛ t
    obtain ⟨x, hx⟩ := hsp y.toMul
    exact ⟨Additive.ofMul x, Additive.toMul.injective hx⟩
  have htInv (d : V.inertiaSubgroup E) : T.comp (σ d) = T :=
    valuationTateSpecialization_inertia V G hc E p d
  have hRightEq : inertiaTorsionFreeDescent p σ T htInv =
      valuationInertiaTorsionFreeSpecialization V G hc E p := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := inertiaTorsionFreeProjection_surjective p σ x
    exact (inertiaTorsionFreeDescent_projection p σ T htInv z).trans
      (valuationInertiaTorsionFreeSpecialization_mk V G hc E p z).symm
  have htInj : Function.Injective (inertiaTorsionFreeDescent p σ T htInv) :=
    hRightEq.symm ▸ (valuationInertiaTorsionFreeSpecialization_bijective_of_dvr
      (K := E) V G hc p hA hp).injective
  have hred : LinearMap.ker S ≤ LinearMap.ker (T.comp A) :=
    characteristicPrimarySpecializationLinear_ker_le_reduction (K := K) (L := L)
      c G hc V mark aj haj p jη xη yη hη s ι hs M eₛ jₛ yₛ hₛ t path hA A hAcoord
  exact ⟨hsInv, inertiaTorsionFreeDescent_bijective_of_reduction_kernel p ρ σ
    S hsInv hsSurj T htInv A ha hAsurj hBoundary hred htInj⟩

end Inertia

end Open
end Valuation
end AnabelianGeometry.GeometricFundamentalGroup
