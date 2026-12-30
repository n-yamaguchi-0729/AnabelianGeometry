/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAbelJacobiPrimaryCoordinates
public import Nyll.EtaleFundamentalGroups.Tame.MarkedAbelJacobiCompositeMonodromy

/-! # Primary Tate coordinates on the composite Abel–Jacobi map -/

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

/-- The original surjective Abel–Jacobi coordinate, expressed on the
representatives of the composite open-to-Jacobian map. -/
theorem exists_tameGenericMarkedAbelJacobiPrimaryLinear_composite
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
    (β : fiber (xη ≫ (jη ≫ genericAJ)) ≅ fiber genericUnit) :
    let a := @tameGenericMarkedAbelJacobiHom R K _ _ _ _ C D.P c _ D.toBase G mark aj haj
      Uη _ _ Ω _ _ jη _ xη y rfl path
    let e := tameProjectionEquivOfCharZero (pullback.snd c (Spec.algebraMap R K)) jη xη
    let op := (fundamentalGroupHom jη xη).comp (ContinuousMonoidHom.ofClass e.symm)
    ∃ A : Additive (AbelianProPQuotient p T) →ₗ[ℤ_[p]] TateModule p ((G).AlgPoints hc K),
      Function.Surjective A ∧
      (∀ g : T, A (Additive.ofMul (AbelianProPQuotient.mk p T g)) =
        (originalPrimePowerTateHom G hc p (a g)).toAdd) ∧
      LinearMap.ker A ≤ LinearMap.ker (AbelianProPQuotient.mapLinear p T op) ∧
      (∀ g : π₁ᵉᵗ(xη), A (Additive.ofMul (AbelianProPQuotient.mk p T (e g))) =
        (originalPrimePowerTateHom G hc p
          (β.conjAut (fundamentalGroupHom (jη ≫ genericAJ) xη g))).toAdd) := by
  intro a e op
  let t : fiber (y ≫ genericAJ) ≅ fiber genericUnit :=
    eqToIso (congrArg fiber (Category.assoc xη jη genericAJ)) ≪≫ β
  obtain ⟨A, hAsurj, hA, hAker⟩ := exists_tameGenericMarkedAbelJacobiPrimaryLinear
    c mark D hD aj p jη xη hcls haj path t
  refine ⟨A, hAsurj, hA, hAker, ?_⟩
  intro g
  have hMono := tameGenericMarkedAbelJacobiHom_mk_composite c G mark aj haj jη xη path β g
  let Φ : π₁ᵉᵗ(genericUnit) → TateModule p ((G).AlgPoints hc K) :=
    fun v => (originalPrimePowerTateHom G hc p v).toAdd
  have hPoint : a (e g) = β.conjAut (fundamentalGroupHom (jη ≫ genericAJ) xη g) := hMono
  have hAt : A (Additive.ofMul (AbelianProPQuotient.mk p T (e g))) = Φ (a (e g)) := hA (e g)
  exact hAt.trans (congrArg Φ hPoint)

end AnabelianGeometry.GeometricFundamentalGroup
