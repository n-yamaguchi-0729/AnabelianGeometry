/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRFibreCyclicH1
public import Nyll.EtaleFundamentalGroups.Cohomology.SigmaAbelianFibreSpecialization
public import Nyll.EtaleFundamentalGroups.Cohomology.MarkedFibreH1Injectivity

/-! # The prime-to-residue-characteristic specialization of a marked complete DVR family -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Cohomology NeronModelInfra GoodReductionJacobian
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

include I hO in
/-- Specialization through the one original complete strictly Henselian
model identifies the prime-to-residue-characteristic abelian groups of its
actual two marked fibres. The supplied path determines the representative formula. -/
theorem exists_markedCompleteDVR_abelianPrimeToSpecialization
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (hPic : RelPicard.RepresentsRelSubPic c ε (RelPicard.algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    {J : Type} [Finite J] (i₀ : J) (m : J → SchemeHomOver (𝟙 (Spec (.of R))) c)
    (hDistinct : ∀ i j, i ≠ j → Disjoint (Set.range (m i).val) (Set.range (m j).val))
    (hRange : (Set.range O.ι)ᶜ = ⋃ i, Set.range (m i).val)
    (t : fiber (x ≫ g) ≅ fiber (y ≫ h)) (sigma : Set ℕ) (hpSigma : p ∉ sigma) :
    ∃ (e : AbelianProSigmaQuotient sigma (Aut (fiber y)) ≃ₜ*
          AbelianProSigmaQuotient sigma (Aut (fiber (y ≫ h))))
      (sp : AbelianProSigmaQuotient sigma (Aut (fiber x)) ≃ₜ*
          AbelianProSigmaQuotient sigma (Aut (fiber y))),
      (∀ v : Aut (fiber y), e (AbelianProSigmaQuotient.mk sigma _ v) =
        AbelianProSigmaQuotient.mk sigma _ (fundamentalGroupHom h y v)) ∧
      ∀ v : Aut (fiber x), e (sp (AbelianProSigmaQuotient.mk sigma _ v)) =
        AbelianProSigmaQuotient.mk sigma _
          ((continuousConjAut t) (fundamentalGroupHom g x v)) := by
  let : IsIntegral U := isIntegral_of_isOpenImmersion O.ι
  let : Scheme.IsSeparated (O : Scheme) := ⟨by
    rw [← terminal.comp_from (O.ι ≫ c)]
    infer_instance⟩
  let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  let : IsNoetherian C := ⟨⟩
  let : QuasiCompact O.ι := inferInstance
  have hInv (n : sigmaTorsionIndices sigma) : IsUnit ((n.val : ℕ) : R) :=
    sigmaTorsionIndices.isUnit_natCast p sigma hpSigma n
  have hSigma (n : sigmaTorsionIndices sigma) : Nat.Coprime p (n.val : ℕ) :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (fun hd ↦ n.property p Fact.out hpSigma hd)
  have hSurj (n : sigmaTorsionIndices sigma) :
      Function.Surjective (constantCohomologyPullback
        h (AddCommGrpCat.of (ZMod (n.val : ℕ))) 1) ∧
      Function.Surjective (constantCohomologyPullback
        g (AddCommGrpCat.of (ZMod (n.val : ℕ))) 1) :=
    markedCompleteDVR_constantCohomologyPullback_cyclic_surjective R p hPic i₀ m hDistinct
      O.ι hRange n.val (hSigma n) inferInstance inferInstance
  have hη (n : sigmaTorsionIndices sigma) :
      Function.Bijective (constantCohomologyPullback g (AddCommGrpCat.of (ZMod (n.val : ℕ))) 1) :=
    ⟨marked_constantCohomologyPullback_cyclic_injective (.of R) C c I O hO n.val (hInv n) η x,
      (hSurj n).2⟩
  have hs (n : sigmaTorsionIndices sigma) :
      Function.Bijective (constantCohomologyPullback h (AddCommGrpCat.of (ZMod (n.val : ℕ))) 1) :=
    ⟨marked_constantCohomologyPullback_cyclic_injective (.of R) C c I O hO n.val (hInv n) s y,
      (hSurj n).1⟩
  exact exists_abelianProSigmaSpecialization_of_cyclicH1_bijective g h x y t L sigma
    (fun n ↦ by simpa only [map_natCast] using (hInv n).map (algebraMap R L)) hη hs

end AnabelianGeometry.WeightFiltration
