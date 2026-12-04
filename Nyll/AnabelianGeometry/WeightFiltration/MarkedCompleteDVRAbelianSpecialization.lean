/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.GenericAbelianFromRelativeLift
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.PrimeToTameProjection
public import Nyll.ProCGroups.Abelian.RelativeAbelianSpecialization

/-! # The abelian specialization kernel over a marked complete DVR -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory ProCGroups ProCGroups.Abelian ProCGroups.ProC

open EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.WeightFiltration

variable {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
  (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [HenselianRing R (IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Algebra R L] [IsScalarTower R E L]
  (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
  {C : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] [GeometricallyConnected c]
  (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)] [Nonempty I.subscheme]
  (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ)

local notation "η" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
local notation "Xη" => Limits.pullback η (O.ι ≫ c)
local notation "Xₛ" => Limits.pullback s (O.ι ≫ c)
local notation "g" => Limits.pullback.snd η (O.ι ≫ c)
local notation "b" => Limits.pullback.snd s (O.ι ≫ c)

include I hO in
/-- The abelianization of the same relative specialization surjects and
has a pro-p kernel on the marked complete model. -/
theorem relativeAbelianSpecialization_primaryKernel
    [ConnectedSpace (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
    [IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ Xη) (y : Spec (.of Λ) ⟶ Xₛ)
    (t : fiber (x ≫ g) ≅ fiber (y ≫ b))
    {Z : Scheme} [IsIntegral Z] (d : Z ⟶ Spec (.of (IsLocalRing.ResidueField R)))
    [SmoothOfRelativeDimension 1 d] (j : Xₛ ⟶ Z) [IsOpenImmersion j] :
    let G := π₁ᵗ(d, j, y)
    let q := tameProjection d j y
    let a := fundamentalGroupHom b y
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom g x)
    ∀ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (a v) = TopologicalAbelianization.mk G (q v)) →
      (∀ v, (primaryQuotientPair p (TopologicalAbelianization G) (r v)).1 =
        rₚ (fundamentalGroupHom O.ι (y ≫ b) v)) →
      let A := TopologicalAbelianization (Aut (fiber x))
      let _ : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
        totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator G)
          (Subgroup.isClosed_closedCommutator G)
      let f : A →ₜ* TopologicalAbelianization G := TopologicalAbelianization.lift (r.comp α)
      Function.Surjective f ∧ HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) f.ker ∧
        f.ker = (primaryQuotientMap p f).ker.comap
            (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) A)) ⊓
          proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) A := by
  intro G q a α r rₚ hr hp A hTot f
  let : TotallyDisconnectedSpace (TopologicalAbelianization G) := hTot
  have hr' : Function.Surjective r := by
    intro u
    obtain ⟨v, hv⟩ := TopologicalAbelianization.surjective_mk G u
    obtain ⟨w, hw⟩ := tameProjection_surjective d j y v
    exact ⟨a w, (hr w).trans ((congrArg (TopologicalAbelianization.mk G) hw).trans hv)⟩
  have hSurj : Function.Surjective (r.comp α) :=
    surjective_generic_relativeAbelianLift R p c I O hO x y t r rₚ hp hr'
  have hSurjF : Function.Surjective f := by
    intro z
    obtain ⟨v, hv⟩ := hSurj z
    exact ⟨TopologicalAbelianization.mk _ v, hv⟩
  have hCompare (sigma : Set ℕ) (hpSigma : p ∉ sigma) :
      Function.Bijective (AbelianProSigmaQuotient.map sigma a) ∧
      Function.Bijective (AbelianProSigmaQuotient.map sigma α) ∧
      Function.Bijective (AbelianProSigmaQuotient.map sigma q) := by
    have h := abelianProSigmaMap_markedCompleteDVR_fibres_bijective R p c I O hO x y sigma hpSigma
    refine ⟨h.1, ?_, tameAbelianProSigmaMap_bijective d j p hpSigma y⟩
    change Function.Bijective (AbelianProSigmaQuotient.map sigma
      ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
        (fundamentalGroupHom g x)))
    rw [AbelianProSigmaQuotient.map_comp]
    exact (AbelianProSigmaQuotient.congr sigma (continuousConjAut t)).bijective.comp h.2
  have hP := proP_ker_abelianSpecialization_of_relative a α q r hr p
    (fun ℓ _ hℓ => hCompare {ℓ} (fun h => hℓ (Set.mem_singleton_iff.mp h).symm))
  let sigma := (Set.singleton p)ᶜ
  have hSigma := hCompare sigma (fun hp => hp (Set.mem_singleton p))
  have hker := ker_abelianSpecialization_le_residual_of_relative
    a α q r hr sigma hSigma.1 hSigma.2.1 hSigma.2.2
  exact ⟨hSurjF, hP, ker_eq_inf_primaryKernel_of_primeToResidual p f hker⟩

end AnabelianGeometry.WeightFiltration
