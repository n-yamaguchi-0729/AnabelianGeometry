/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRPrimeToSpecialization
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.PrimeToTameProjection

/-! # Prime-to-characteristic specialization on the actual tame fibre -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Tame NeronModelInfra GoodReductionJacobian
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

variable {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
  (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [HenselianRing R (IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Algebra R L] [IsScalarTower R E L]
  (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
  {C : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
  (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ)

local notation "η" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
local notation "U" => (O : Scheme)
variable [ConnectedSpace (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
  [ConnectedSpace (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
  {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c))
  (y : Spec (.of Λ) ⟶
    Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) (O.ι ≫ c))

local notation "g" => Limits.pullback.snd η (O.ι ≫ c)
local notation "h" => Limits.pullback.snd s (O.ι ≫ c)

variable {Xₛ : Scheme} [IsIntegral Xₛ] [IsIntegral (Limits.pullback
  (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) (O.ι ≫ c))]


include I hO in
/-- The prime-to-characteristic specialization of the literal generic open
lands in the tame abelian quotient of the literal closed open. Both maps
to the total open are evaluated along the same chosen path. -/
theorem exists_markedCompleteDVR_tameAbelianPrimeToSpecialization
    (cₛ : Xₛ ⟶ Spec (.of (IsLocalRing.ResidueField R))) [SmoothOfRelativeDimension 1 cₛ]
    (jₛ : Limits.pullback s (O.ι ≫ c) ⟶ Xₛ) [IsOpenImmersion jₛ]
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (hPic : RelPicard.RepresentsRelSubPic c ε (RelPicard.algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    {J : Type} [Finite J] (i₀ : J) (m : J → SchemeHomOver (𝟙 (Spec (.of R))) c)
    (hDistinct : ∀ i j, i ≠ j → Disjoint (Set.range (m i).val) (Set.range (m j).val))
    (hRange : (Set.range O.ι)ᶜ = ⋃ i, Set.range (m i).val)
    (t : fiber (x ≫ g) ≅ fiber (y ≫ h)) (sigma : Set ℕ) (hpSigma : p ∉ sigma) :
    ∃ (e : AbelianProSigmaQuotient sigma (π₁ᵗ(cₛ, jₛ, y)) ≃ₜ*
          AbelianProSigmaQuotient sigma (Aut (fiber (y ≫ h))))
      (sp : AbelianProSigmaQuotient sigma (Aut (fiber x)) ≃ₜ*
          AbelianProSigmaQuotient sigma (π₁ᵗ(cₛ, jₛ, y))),
      (∀ v : Aut (fiber y), e (AbelianProSigmaQuotient.mk sigma _ (tameProjection cₛ jₛ y v)) =
        AbelianProSigmaQuotient.mk sigma _ (fundamentalGroupHom h y v)) ∧
      ∀ v : Aut (fiber x), e (sp (AbelianProSigmaQuotient.mk sigma _ v)) =
        AbelianProSigmaQuotient.mk sigma _
          ((continuousConjAut t) (fundamentalGroupHom g x v)) := by
  obtain ⟨e, sp, he, hsp⟩ := exists_markedCompleteDVR_abelianPrimeToSpecialization
    R p c I O hO x y hPic i₀ m hDistinct hRange t sigma hpSigma
  let f := AbelianProSigmaQuotient.map sigma (tameProjection cₛ jₛ y)
  let q : AbelianProSigmaQuotient sigma (Aut (fiber y)) ≃ₜ*
      AbelianProSigmaQuotient sigma (π₁ᵗ(cₛ, jₛ, y)) :=
    ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous_toFun
      (tameAbelianProSigmaMap_bijective cₛ jₛ p hpSigma y)
  have hq (v : Aut (fiber y)) : q (AbelianProSigmaQuotient.mk sigma _ v) =
      AbelianProSigmaQuotient.mk sigma _ (tameProjection cₛ jₛ y v) := rfl
  refine ⟨q.symm.trans e, sp.trans q, ?_, ?_⟩
  · intro v
    change e (q.symm (AbelianProSigmaQuotient.mk sigma _ (tameProjection cₛ jₛ y v))) = _
    rw [← hq v, q.symm_apply_apply]
    exact he v
  · intro v
    change e (q.symm (q (sp (AbelianProSigmaQuotient.mk sigma _ v)))) = _
    rw [q.symm_apply_apply]
    exact hsp v

end AnabelianGeometry.WeightFiltration
