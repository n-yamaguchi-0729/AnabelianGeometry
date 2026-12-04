/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRClosedAbelian
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ClosedOpenProperSurjectivity
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedClosedArithmeticSpecialization

/-! # The arithmetic lift family of the native marked mixed specialization -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

variable {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
  (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [HenselianRing R (IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Algebra R L] [IsScalarTower R E L]
  (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
  {C : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyConnected c]
  (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)] [Nonempty I.subscheme]
  (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ)

local notation "κ" => IsLocalRing.ResidueField R
local notation "η" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
local notation "Wη" => Limits.pullback η (O.ι ≫ c)
local notation "Wₛ" => Limits.pullback s (O.ι ≫ c)
local notation "a" => Limits.pullback.snd η (O.ι ≫ c)
local notation "b" => Limits.pullback.snd s (O.ι ≫ c)
local notation "Z" => Limits.pullback c s
local notation "d" => Limits.pullback.snd c s
local notation "j" => coefficientModelMap s c O.ι ≫ Iso.hom (pullbackSymmetry s c)

include I hO in
/-- The fixed native relative lifts and the mixed specialization on a
completed marked model admit the corresponding original arithmetic lift
for every compatible action. -/
theorem nonempty_markedOpenArithmeticLift_of_nativeSpecialization
    [ConnectedSpace (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
    [IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) (O.ι ≫ c))]
    [IsIntegral (Limits.pullback c (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))]
    [SmoothOfRelativeDimension 1 d] [IsOpenImmersion j]
    (k : Type) [Field k] [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    {C₀ U₀ : Scheme} [IsIntegral C₀] [IsIntegral U₀] [CompactSpace U₀] [QuasiSeparatedSpace U₀]
    (c₀ : C₀ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₀] (i₀ : U₀ ⟶ C₀) [IsOpenImmersion i₀] :
    let fₛ := i₀ ≫ c₀
    let β := Spec.algebraMap k κ
    let V := pullback β fₛ
    ∀ [IsIntegral V] (J : Wₛ ≅ V) (M : TameGenericMarking k κ fₛ),
    let Λ := SeparableClosure U₀.functionField
    let _ : Algebra V.functionField Λ := M.fieldAlgebra
    ∀ (y : Spec (.of Λ) ⟶ Wₛ), y ≫ J.hom = V.genericExtensionMorphism Λ →
    ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Wη)
      (t : fiber (x ≫ a) ≅ fiber (y ≫ b)),
    let yₛ := y ≫ J.hom
    let bₛ := pullback.snd β fₛ
    let π := tameArithmeticProjection k κ c₀ i₀ (yₛ ≫ bₛ)
    let G := π₁ᵗ(d, j, y)
    let q := tameProjection d j y
    let g := (tameProjection c₀ i₀ (yₛ ≫ bₛ)).comp
      ((fundamentalGroupHom bₛ yₛ).comp (fundamentalGroupHom J.hom y))
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    ∀ (S : G ≃ₜ* π.ker), (∀ v, (S (q v)).val = g v) →
    ∀ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (fundamentalGroupHom b y v) = TopologicalAbelianization.mk G (q v)) →
      (∀ v, (primaryQuotientPair p _ (r v)).1 = rₚ (fundamentalGroupHom O.ι (y ≫ b) v)) →
    ∀ (sigma : Set ℕ),
    let m := MixedAbelianProSigma.mk (G := G) sigma
    let mη := MixedAbelianProSigma.mk (G := π₁ᵉᵗ(x)) sigma
    let Δ := MixedAbelianProSigma.Quotient (G := G) sigma
    ∀ (u : π₁ᵉᵗ(y ≫ b) →ₜ* Δ)
      (sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma →ₜ* Δ),
      u.comp (fundamentalGroupHom b y) = m.comp q → sp.comp mη = u.comp α →
      (TopologicalAbelianization.mkₜ Δ).comp u = (TopologicalAbelianization.map m).comp r →
      (∀ u' : π₁ᵉᵗ(y ≫ b) →ₜ* Δ,
        (u'.comp (fundamentalGroupHom b y) = m.comp q ∧
          (TopologicalAbelianization.mkₜ Δ).comp u' = (TopologicalAbelianization.map m).comp r) →
        u' = u) →
    ∀ (ν : Gal(κ/k)) (Fη : Wη ≅ Wη) (Fₛ : Wₛ ≅ Wₛ) (F₀ : (O : Scheme) ≅ O) (FD : C ≅ C),
      Fη.hom ≫ a = a ≫ F₀.hom → Fₛ.hom ≫ b = b ≫ F₀.hom →
      F₀.hom ≫ O.ι = O.ι ≫ FD.hom →
      Fₛ.hom ≫ J.hom = J.hom ≫ (coefficientBaseChangeIso k κ fₛ ν).hom →
    ∀ (tη : fiber (x ≫ Fη.hom) ≅ fiber x) (_tₛ : fiber (y ≫ Fₛ.hom) ≅ fiber y),
      let Dη := FullOuterEquiv.schemeIsoGroupEquiv x x Fη (pullbackFiberIso Fη.hom x ≪≫ tη)
      Nonempty (ClosedMixedFibreArithmeticLift sigma π q g sp Dη ν⁻¹) := by
  intro fₛ β V hV J M Λ hField y hy Ω hΩ hΩsep x t yₛ bₛ π G q g α
    S hS r rp hr hPrimary sigma m mη Δ u sp hu hsp hAb hUnique ν Fη Fₛ F₀ FD hη hs h₀ hFₛ tη tₛ Dη
  let : ConnectedSpace (Wₛ : Scheme) := inferInstance
  let : ConnectedSpace (O : Scheme) := inferInstance
  have hp : p ∉ (Set.singleton p)ᶜ := fun h => h (Set.mem_singleton p)
  have hPrime := (abelianProSigmaMap_markedCompleteDVR_closed_bijective R p c I O hO x y
    (Set.singleton p)ᶜ hp).surjective
  have hProper := fundamentalGroupHom_closedOpen_comp_surjective_of_strictHenselian c O.ι y
  have hRep (v : π₁ᵉᵗ(x)) : sp (mη v) = u (t.conjAut (fundamentalGroupHom a x v)) :=
    DFunLike.congr_fun hsp v
  exact nonempty_closedMixedFibreArithmeticLift_of_markedCoefficientSquare
    k κ c₀ i₀ J M y hy ν Fₛ hFₛ a b O.ι Fη F₀ FD hη hs h₀ x t tη tₛ q S hS
    p hProper hPrime r rp hr hPrimary sigma u hu hAb hUnique sp hRep

end AnabelianGeometry.WeightFiltration
