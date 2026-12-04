/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.GenericCompactificationSurjective
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRClosedAbelian
public import Nyll.ProCGroups.Abelian.PrimaryQuotientSurjectivity

/-! # Generic surjectivity for the specified relative abelian lift -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory ProCGroups ProCGroups.Abelian ProCGroups.ProC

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
/-- The original geometric generic open surjects onto any relative abelian
lift with a primary factor through the proper relative model. -/
theorem surjective_generic_relativeAbelianLift
    [ConnectedSpace (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
    [ConnectedSpace (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ Xη) (y : Spec (.of Λ) ⟶ Xₛ)
    (t : fiber (x ≫ g) ≅ fiber (y ≫ b))
    {A : Type 1} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (r : π₁ᵉᵗ(y ≫ b) →ₜ* A)
    (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* (A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A))
    (hp : ∀ v, (primaryQuotientPair p A (r v)).1 = rₚ (fundamentalGroupHom O.ι (y ≫ b) v))
    (hr : Function.Surjective r) :
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom g x)
    Function.Surjective (r.comp α) := by
  intro α
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have hproper := relativeOpen_generic_compactification_surjective_along_path
    (↥R) c O.ι η x (y ≫ b) t
  let sigma := (Set.singleton p)ᶜ
  have hsigma : p ∉ sigma := fun h => h (Set.mem_singleton p)
  have hg := (abelianProSigmaMap_markedCompleteDVR_fibres_bijective
    R p c I O hO x y sigma hsigma).2
  let e := AbelianProSigmaQuotient.congr sigma (continuousConjAut t)
  have he : AbelianProSigmaQuotient.map sigma α =
      (ContinuousMonoidHom.toContinuousMonoidHom e).comp
        (AbelianProSigmaQuotient.map sigma (fundamentalGroupHom g x)) := by
    apply AbelianProSigmaQuotient.hom_ext
    intro v
    rfl
  have hη : Function.Surjective (AbelianProSigmaQuotient.map sigma α) :=
    he.symm ▸ e.surjective.comp hg.surjective
  exact surjective_comp_of_primary_factorization p α (fundamentalGroupHom O.ι (y ≫ b))
    r rₚ hp hr hproper hη

end AnabelianGeometry.WeightFiltration
