/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Tame.MarkedAbelJacobiUnitPath
public import Nyll.JacobianVarieties.Kummer.RelativeAbelJacobiGenericSurjectivity
public import Nyll.JacobianVarieties.Kummer.RelativeAbelJacobiOriginalTatePrimaryKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective

/-! # The linear Tate map of the original open curve and its compactification kernel -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory Limits
open CategoryTheory.PreGaloisCategory CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RelPicard EtaleFundamentalGroups.Tame
open GoodReductionJacobian NeronModelInfra
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open ProCGroups ProCGroups.Abelian JacobianVarieties.Kummer

namespace AnabelianGeometry.GeometricFundamentalGroup

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K]
  {C : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyConnected c]
  (mark : SchemeHomOver (𝟙 (Spec (.of R))) c)
  (D : RelativePic0Designation R c) (hD : RepresentsRelSubPic c mark (algEquivZeroCut c mark) D)
  [Smooth D.toBase] [IsProper D.toBase] [GeometricallyConnected D.toBase]
  (aj : SchemeHomOver c D.toBase)
  (p : ℕ) [Fact p.Prime]

local notation "G" => RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c mark) hD
local notation "hc" => RepresentsRelSubPic.relativeGroupLaw_isCommutative
  (P := algEquivZeroGroupCut c mark) hD
local notation "genericMark" => markedProperFiberPoint c mark (Spec.algebraMap R K)
local notation "genericAJ" =>
  properFamilyFiberMap c D.toBase aj.val aj.property (Spec.algebraMap R K)
local notation "genericUnit" => Subtype.val (RelativeGroupLaw.one
  (RelativeGroupLaw.baseChange (Spec.algebraMap R K) G) (𝟙 (Spec (CommRingCat.of K))))

variable {Uη : Scheme} [IsIntegral Uη] [IsIntegral (Limits.pullback c (Spec.algebraMap R K))]
  {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (jη : Uη ⟶ Limits.pullback c (Spec.algebraMap R K)) [IsOpenImmersion jη]
  (xη : Spec (.of Ω) ⟶ Uη)

local notation "T" => π₁ᵗ(pullback.snd c (Spec.algebraMap R K), jη, xη)
local notation "y" => xη ≫ jη

/-- The original Abel–Jacobi maps give a surjective linear map on the
geometric tame primary quotient. Its kernel maps to zero on
the proper geometric curve. -/
theorem exists_tameGenericMarkedAbelJacobiPrimaryLinear
    (hcls : ∀ (L : Type) [Field L] (t : Spec (.of L) ⟶ Spec (.of R))
      (x : SchemeHomOver t c),
      Nonempty ((hD.poincare.pullbackAlong
        ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans
          ((congrArg (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint c (t ≫ mark.val)
            ((Category.assoc _ _ _).trans
              ((congrArg (t ≫ ·) mark.property).trans (Category.comp_id t)))).idealModule))
    (haj : mark.val ≫ aj.val = ((G).one (𝟙 (Spec (.of R)))).val)
    (path : fiber y ≅ fiber genericMark)
    (β : fiber (y ≫ genericAJ) ≅ fiber genericUnit) :
    let a := @tameGenericMarkedAbelJacobiHom R K _ _ _ _ C D.P c _ D.toBase G mark aj haj
      Uη _ _ Ω _ _ jη _ xη y rfl path
    let γ := (tameProjectionEquivOfCharZero (pullback.snd c (Spec.algebraMap R K)) jη xη).symm
    let op := (fundamentalGroupHom jη xη).comp (ContinuousMonoidHom.ofClass γ)
    ∃ A : Additive (AbelianProPQuotient p T) →ₗ[ℤ_[p]] TateModule p ((G).AlgPoints hc K),
      Function.Surjective A ∧
      (∀ g : T, A (Additive.ofMul (AbelianProPQuotient.mk p T g)) =
        (originalPrimePowerTateHom G hc p (a g)).toAdd) ∧
      LinearMap.ker A ≤ LinearMap.ker (AbelianProPQuotient.mapLinear p T op) := by
  intro a γ op
  let f := (fundamentalGroupHom genericAJ y).comp op
  let b := (ContinuousMonoidHom.ofClass (continuousConjAut β)).comp f
  let base := pullback.snd c (Spec.algebraMap R K)
  let : Smooth base := SmoothOfRelativeDimension.smooth 1 base
  let : IsNormalIntegral (Limits.pullback c (Spec.algebraMap R K)) :=
    IsNormalIntegral.of_stalks _
      (fun z ↦ (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field base z).2)
  let : IsLocallyNoetherian (Limits.pullback c (Spec.algebraMap R K)) :=
    LocallyOfFiniteType.isLocallyNoetherian base
  have hop : Function.Surjective op :=
    (fundamentalGroupHom_surjective_of_isOpenImmersion jη xη).comp γ.surjective
  have hf : Function.Surjective f :=
    (relative_abelJacobi_generic_fundamentalGroupHom_surjective c mark D hD aj hcls y).comp hop
  obtain ⟨A, hSurj, hA⟩ := exists_originalPrimePowerTateLinear G hc p b
    ((continuousConjAut β).surjective.comp hf)
  have hβ (g : T) : a g = b g :=
    tameGenericMarkedAbelJacobiHom_eq_of_unitPath c G mark aj haj jη xη y rfl path β g
  have hRep (g : T) :
      A (Additive.ofMul (AbelianProPQuotient.mk p T g)) =
        (originalPrimePowerTateHom G hc p (a g)).toAdd :=
    (hA g).trans (congrArg (fun v ↦ (originalPrimePowerTateHom G hc p v).toAdd) (hβ g).symm)
  refine ⟨A, hSurj, hRep, ?_⟩
  intro w hw
  obtain ⟨d, hd⟩ := AbelianProPQuotient.surjective_mk p T w.toMul
  have he : Additive.ofMul (AbelianProPQuotient.mk p T d) = w := congrArg Additive.ofMul hd
  rw [← he, LinearMap.mem_ker, hA] at hw
  have hzero : originalPrimePowerTateHom G hc p
      (β.conjAut (fundamentalGroupHom genericAJ y (op d))) = 1 :=
    Multiplicative.toAdd.injective hw
  have hz := relative_abelJacobi_originalPrimePowerTate_eq_one_imp_class_eq_one
    c mark D hD aj hcls p y β (op d) hzero
  rw [← he, LinearMap.mem_ker]
  change Additive.ofMul (AbelianProPQuotient.map p op (AbelianProPQuotient.mk p T d)) = 0
  rw [AbelianProPQuotient.map_apply_mk]
  exact congrArg Additive.ofMul hz

end AnabelianGeometry.GeometricFundamentalGroup
