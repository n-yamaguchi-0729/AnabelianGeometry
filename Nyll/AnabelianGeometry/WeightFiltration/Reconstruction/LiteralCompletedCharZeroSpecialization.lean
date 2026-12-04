/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRResidueCharZeroFibreMaps

/-! # The full abelian specialization of the residue-characteristic-zero open -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups.Tame IsLocalRing
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

universe u

/-- Bijectivity on the actual all-primes abelian quotient implies bijectivity
on the full topological abelianization. -/
theorem topologicalAbelianizationMap_bijective_of_allPrimes
    {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (f : G →ₜ* H) (hf : Function.Bijective (AbelianProSigmaQuotient.map Set.univ f)) :
    Function.Bijective (TopologicalAbelianization.map f) := by
  let qG := TopologicalAbelianization.lift (AbelianProSigmaQuotient.mk Set.univ G)
  let qH := TopologicalAbelianization.lift (AbelianProSigmaQuotient.mk Set.univ H)
  have hG : Function.Bijective qG :=
    AbelianProSigmaQuotient.lift_mk_bijective_of_contains_primes Set.univ G
      (fun _ _ => Set.mem_univ _)
  have hH : Function.Bijective qH :=
    AbelianProSigmaQuotient.lift_mk_bijective_of_contains_primes Set.univ H
      (fun _ _ => Set.mem_univ _)
  have h (a : TopologicalAbelianization G) :
      qH (TopologicalAbelianization.map f a) = AbelianProSigmaQuotient.map Set.univ f (qG a) := by
    obtain ⟨v, rfl⟩ := TopologicalAbelianization.surjective_mk G a
    rfl
  refine ⟨fun a b hab => hG.injective (hf.injective ((h a).symm.trans ?_)), ?_⟩
  · exact (congrArg qH hab).trans (h b)
  · intro b
    obtain ⟨a, ha⟩ := (hf.surjective.comp hG.surjective) (qH b)
    exact ⟨a, hH.injective ((h a).trans ha)⟩

section

variable {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
  (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [HenselianRing R (maximalIdeal R)] [IsAdicComplete (maximalIdeal R) R]
  [IsAlgClosed (ResidueField R)] [Algebra R L] [IsScalarTower R E L]
  [CharZero (ResidueField R)]
  {C : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  (c : C ⟶ Spec (.of R)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
  (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)] [Nonempty I.subscheme]
  (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ)

local notation "η" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (residue R))
local notation "Xₛ" => Limits.pullback s (O.ι ≫ c)
local notation "Xη" => Limits.pullback η (O.ι ≫ c)
local notation "g" => Limits.pullback.snd η (O.ι ≫ c)
local notation "b" => Limits.pullback.snd s (O.ι ≫ c)

include I hO in
/-- The full residue-characteristic-zero abelian specialization is an
isomorphism, with the original total-space path on the chosen geometric points. -/
theorem exists_completedDVR_fullTameAbelianSpecialization_residueCharZero
    [ConnectedSpace (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
    [IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (residue R))) (O.ι ≫ c))]
    {Z : Scheme} [IsIntegral Z] (d : Z ⟶ Spec (.of (ResidueField R)))
    [SmoothOfRelativeDimension 1 d] (j : Xₛ ⟶ Z) [IsOpenImmersion j]
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ Xη) (y : Spec (.of Λ) ⟶ Xₛ)
    (t : fiber (x ≫ g) ≅ fiber (y ≫ b)) :
    let G := π₁ᵗ(d, j, y)
    let A := TopologicalAbelianization G
    ∃ r : π₁ᵉᵗ(y ≫ b) →ₜ* A,
      (∀ z, r (fundamentalGroupHom b y z) =
        TopologicalAbelianization.mk G (tameProjection d j y z)) ∧
      let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
        (fundamentalGroupHom g x)
      Function.Bijective (TopologicalAbelianization.lift (r.comp α)) := by
  intro G A
  have hFibres := abelianProSigmaMap_markedCompleteDVR_fibres_bijective_residueCharZero
    R c I O hO x y Set.univ
  let S := TopologicalAbelianization.map (fundamentalGroupHom b y)
  let H := TopologicalAbelianization.map (fundamentalGroupHom g x)
  let eₛ := ContinuousMulEquiv.ofBijectiveCompactToT2 S.toMonoidHom S.continuous_toFun
    (topologicalAbelianizationMap_bijective_of_allPrimes _ hFibres.1)
  let eη := ContinuousMulEquiv.ofBijectiveCompactToT2 H.toMonoidHom H.continuous_toFun
    (topologicalAbelianizationMap_bijective_of_allPrimes _ hFibres.2)
  let J := TopologicalAbelianization.congr (tameProjectionEquivOfCharZero d j y)
  let T := TopologicalAbelianization.congr (continuousConjAut t)
  let e := eₛ.symm.trans J
  let r := (ContinuousMonoidHom.toContinuousMonoidHom e).comp
    (TopologicalAbelianization.mkₜ (π₁ᵉᵗ(y ≫ b)))
  refine ⟨r, fun z => ?_, ?_⟩
  · change J (eₛ.symm (eₛ (TopologicalAbelianization.mk _ z))) = _
    rw [eₛ.symm_apply_apply]
    rfl
  · intro α
    let F := eη.trans (T.trans e)
    have hF : TopologicalAbelianization.lift (r.comp α) =
        ContinuousMonoidHom.toContinuousMonoidHom F := by
      apply TopologicalAbelianization.hom_ext
      intro z
      rfl
    rw [hF]
    exact F.bijective

end

end AnabelianGeometry.WeightFiltration
