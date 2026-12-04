/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRResidueCharZeroMixed
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRTameMixedSpecializationKernel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedFiniteEtaleBoundary
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve

/-! # The mixed criterion on the actual completed marked pair -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open NeronModelInfra GoodReductionJacobian
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem exists_tameMixedSpecialization_of_closedFibreEquiv
    {A B T G : Type u}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T] [T2Space T]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (sigma : Set ℕ) (a : B →ₜ* T) (q : B ≃ₜ* G) (α : A →ₜ* T)
    (ha : Function.Bijective (MixedAbelianProSigma.map sigma a))
    (s : MixedAbelianProSigma.Quotient (G := A) sigma ≃ₜ*
      MixedAbelianProSigma.Quotient (G := B) sigma)
    (h : ∀ v : A, MixedAbelianProSigma.map sigma a (s (MixedAbelianProSigma.mk sigma v)) =
      MixedAbelianProSigma.mk sigma (α v))
    (hcrit : FiniteSpecializationFactorCriterion (ContinuousMonoidHom.toContinuousMonoidHom s)) :
    let Δ := MixedAbelianProSigma.Quotient (G := G) sigma
    ∃ (u : T →ₜ* Δ) (sp : MixedAbelianProSigma.Quotient (G := A) sigma →ₜ* Δ),
      u.comp a = (MixedAbelianProSigma.mk sigma).comp
        (ContinuousMonoidHom.toContinuousMonoidHom q) ∧
      sp.comp (MixedAbelianProSigma.mk sigma) = u.comp α ∧ Function.Surjective sp ∧
      FiniteSpecializationFactorCriterion sp := by
  intro Δ
  let f := MixedAbelianProSigma.map sigma a
  let d := ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous_toFun ha
  let e := MixedAbelianProSigma.congr sigma q
  let b := (ContinuousMonoidHom.toContinuousMonoidHom e).comp
    (ContinuousMonoidHom.toContinuousMonoidHom d.symm)
  let u := b.comp (MixedAbelianProSigma.mk sigma)
  let sp := (ContinuousMonoidHom.toContinuousMonoidHom e).comp
    (ContinuousMonoidHom.toContinuousMonoidHom s)
  refine ⟨u, sp, ?_, ?_, e.surjective.comp s.surjective,
    finiteSpecializationFactorCriterion_postcomp_equiv _ e hcrit⟩
  · apply ContinuousMonoidHom.ext
    intro v
    change e (d.symm (d (MixedAbelianProSigma.mk sigma v))) = MixedAbelianProSigma.mk sigma (q v)
    exact (congrArg e (d.symm_apply_apply (MixedAbelianProSigma.mk sigma v))).trans
      (MixedAbelianProSigma.congr_apply_mk sigma q v)
  · apply ContinuousMonoidHom.ext
    intro v
    change e (s (MixedAbelianProSigma.mk sigma v)) =
      e (d.symm (MixedAbelianProSigma.mk sigma (α v)))
    exact (congrArg e (d.symm_apply_apply (s (MixedAbelianProSigma.mk sigma v)))).symm.trans
      (congrArg (fun z => e (d.symm z)) (h v))

variable {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
  (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [HenselianRing R (IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Algebra R L] [IsScalarTower R E L]
  {C : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
  (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)] [Nonempty I.subscheme]
  (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ)

local notation "k" => IsLocalRing.ResidueField R
local notation "η" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
local notation "g" => Limits.pullback.snd η (O.ι ≫ c)
local notation "b" => Limits.pullback.snd s (O.ι ≫ c)

variable [ConnectedSpace (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
  [IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (O.ι ≫ c) : Scheme)]
  [IsNormalIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (O.ι ≫ c) : Scheme)]
  [IsLocallyNoetherian (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (O.ι ≫ c) : Scheme)]
  {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c))

include I hO in
/-- The actual completed marked model has the finite mixed criterion at
its canonical closed geometric point. A nonempty finite étale boundary
supplies the marking and the relative Picard scheme in positive residue
characteristic. -/
theorem exists_completedDVR_tameMixedSpecialization_of_finiteEtale_boundary
    {Z : Scheme} [IsIntegral Z] [IsNormalIntegral Z]
    (d : Z ⟶ Spec (.of k)) [IsProper d] [SmoothOfRelativeDimension 1 d]
    (e : Z ≅ Limits.pullback c s)
    (j : Limits.pullback s (O.ι ≫ c) ⟶ Z) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hSquare : b ≫ O.ι = j ≫ e.hom ≫ Limits.pullback.fst c s)
    (r : ℕ) [CharP k r] (sigma : Set ℕ) (hr : r = 0 ∨ r ∉ sigma) :
    let V := Limits.pullback s (O.ι ≫ c)
    let y := V.genericExtensionMorphism (SeparableClosure V.functionField)
    ∀ (t : fiber (x ≫ g) ≅ fiber (y ≫ b)),
    let a := fundamentalGroupHom b y
    let q := tameProjection d j y
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom g x)
    let Δ := MixedAbelianProSigma.Quotient (G := π₁ᵗ(d, j, y)) sigma
    ∃ (u : π₁ᵉᵗ(y ≫ b) →ₜ* Δ)
      (sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma →ₜ* Δ),
      u.comp a = (MixedAbelianProSigma.mk sigma).comp q ∧
      sp.comp (MixedAbelianProSigma.mk sigma) = u.comp α ∧
      Function.Surjective sp ∧ FiniteSpecializationFactorCriterion sp := by
  intro V y t a q α Δ
  rcases CharP.char_is_prime_or_zero k r with hp | hz
  · let : Fact r.Prime := ⟨hp⟩
    have hr' := hr.resolve_left hp.ne_zero
    let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
    let : GeometricallyIntegral c := Smooth.geometricallyIntegral_of_geometricallyConnected c
    let : Algebra k Z.functionField := (baseToFunctionField d).toAlgebra
    let M := CurveModel.ofSmoothProperCurve d
    let : IsNormalIntegral M.C := inferInstanceAs (IsNormalIntegral Z)
    let jM : V ⟶ M.C := j
    let : IsOpenImmersion jM := inferInstanceAs (IsOpenImmersion j)
    let : QuasiCompact jM := inferInstanceAs (QuasiCompact j)
    let : QuasiSeparated jM := inferInstanceAs (QuasiSeparated j)
    obtain ⟨mark, D, hD, _, _, _, hBundle, _⟩ :=
      exists_relativePic0_of_finiteEtale_marked_smoothProper R c I
    let : Smooth D.toBase := hBundle.smooth
    let : IsProper D.toBase := hBundle.proper
    obtain ⟨T, hT, m, hm, hs, hd, hne⟩ :=
      exists_finiteEtaleBoundarySections_of_strictHenselian c I
    let : Finite T := hT
    let m' (i : T) : SchemeHomOver (𝟙 (Spec (.of R))) c := ⟨m i, hm i⟩
    let i₀ := Classical.choice (hne.mpr (inferInstance : Nonempty I.subscheme))
    have hRange : (Set.range O.ι)ᶜ = ⋃ i, Set.range (m' i).val := by
      rw [Scheme.Opens.range_ι, hO, compl_compl]
      exact hs
    obtain ⟨u, sp, hU, hSp, hSurj, hCrit, _⟩ :=
      exists_markedCompleteDVR_tameMixedSpecialization_finiteCriterion R r c I O hO x M e
        jM hSquare hD m' i₀ hd hRange t sigma hr'
    exact ⟨u, sp, hU, hSp, hSurj, hCrit⟩
  · let : CharP k 0 := hz ▸ (inferInstance : CharP k r)
    let : CharZero k := CharP.charP_to_charZero k
    have hFibre := mixedMap_markedCompleteDVR_fibres_bijective_residueCharZero R c I O hO x y sigma
    obtain ⟨sp, hSp, hCrit⟩ :=
      exists_markedCompleteDVR_mixedSpecialization_residueCharZero R c I O hO x y t sigma
    let q' := tameProjectionEquivOfCharZero d j y
    refine exists_tameMixedSpecialization_of_closedFibreEquiv sigma a q' α hFibre.2.1 sp ?_ hCrit
    intro v
    have hv := DFunLike.congr_fun hSp (MixedAbelianProSigma.mk sigma v)
    exact hv.trans (MixedAbelianProSigma.congr_apply_mk sigma (continuousConjAut t)
      (fundamentalGroupHom g x v))

end AnabelianGeometry.WeightFiltration
