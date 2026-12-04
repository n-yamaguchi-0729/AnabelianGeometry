/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRClosedAbelian
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRRelativePrimary
public import Nyll.ProCGroups.Abelian.PrimaryQuotientSplitting
public import Nyll.ProCGroups.Abelian.MaximalAbelianProP
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedAbelianSpecializationRepoint

/-! # The native abelian tame specialization at the chosen geometric points -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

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

local notation "k" => IsLocalRing.ResidueField R
local notation "η" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
local notation "Xη" => Limits.pullback η (O.ι ≫ c)
local notation "Xₛ" => Limits.pullback s (O.ι ≫ c)
local notation "g" => Limits.pullback.snd η (O.ι ≫ c)
local notation "b" => Limits.pullback.snd s (O.ι ≫ c)

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

include I hO in
/-- The completed model supplies both relative lifts at its closed generic
marking. The proper reduction supplies the characteristic-primary coordinate
and the actual fibre comparison supplies every other prime. -/
theorem exists_completedDVR_relativeTameAbelianLift_at_genericPoint
    [ConnectedSpace (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
    [IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    [IsNormalIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    [IsLocallyNoetherian (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    {F : Type} [Field F] [Algebra k F] (M : CurveModel k F) [IsNormalIntegral M.C]
    (e : M.C ≅ Limits.pullback c s) (j : Xₛ ⟶ M.C)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hSquare : b ≫ O.ι = j ≫ e.hom ≫ Limits.pullback.fst c s)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Xη) :
    let y := (Xₛ).genericExtensionMorphism (SeparableClosure (Xₛ).functionField)
    let G := π₁ᵗ(M.toBase, j, y)
    ∃ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (fundamentalGroupHom b y v) =
        TopologicalAbelianization.mk G (tameProjection M.toBase j y v)) ∧
      ∀ v, (primaryQuotientPair p _ (r v)).1 = rₚ (fundamentalGroupHom O.ι (y ≫ b) v) := by
  intro y G
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  have hPrimary := exists_proper_relativeTameCharacteristicPrimary p c M e j b O.ι hSquare
  obtain ⟨rₚ, hrₚ⟩ := hPrimary
  let sigma : Set ℕ := ({p} : Set ℕ)ᶜ
  have hpSigma : p ∉ sigma := fun hmem => hmem (Set.mem_singleton p)
  let a := AbelianProSigmaQuotient.map sigma (fundamentalGroupHom b y)
  have ha : Function.Bijective a :=
    (abelianProSigmaMap_markedCompleteDVR_fibres_bijective R p c I O hO x y sigma hpSigma).1
  let e₀ := ContinuousMulEquiv.ofBijectiveCompactToT2 a.toMonoidHom a.continuous_toFun ha
  let q := tameProjection M.toBase j y
  let r₀ := (AbelianProSigmaQuotient.map sigma q).comp
    ((ContinuousMonoidHom.toContinuousMonoidHom e₀.symm).comp
      (AbelianProSigmaQuotient.mk sigma (π₁ᵉᵗ(y ≫ b))))
  have hr₀ (v : π₁ᵉᵗ(y)) : r₀ (fundamentalGroupHom b y v) =
      AbelianProSigmaQuotient.mk sigma G (q v) := by
    let z := AbelianProSigmaQuotient.mk sigma (π₁ᵉᵗ(y)) v
    change AbelianProSigmaQuotient.map sigma q (e₀.symm (e₀ z)) = _
    exact congrArg (AbelianProSigmaQuotient.map sigma q) (e₀.symm_apply_apply z)
  let A := TopologicalAbelianization G
  let : TotallyDisconnectedSpace A :=
    totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator G)
      (Subgroup.isClosed_closedCommutator G)
  let u := primaryQuotientPairEquiv p A
  let f := fundamentalGroupHom O.ι (y ≫ b)
  let r := (ContinuousMonoidHom.toContinuousMonoidHom u.symm).comp ((rₚ.comp f).prod r₀)
  refine ⟨r, rₚ, ?_, ?_⟩
  · intro v
    apply u.injective
    let m := fundamentalGroupHom b y v
    have hEq : (rₚ (f m), r₀ m) = u (TopologicalAbelianization.mk G (q v)) :=
      Prod.ext (hrₚ v) (hr₀ v)
    exact (u.apply_symm_apply (rₚ (f m), r₀ m)).trans hEq
  · intro v
    exact congrArg Prod.fst (u.apply_symm_apply (rₚ (f v), r₀ v))

include I hO in
/-- The relative lifts of the completed model transport to the chosen
closed geometric point. Its finite étale boundary only needs to be split
over the completed strict base. -/
theorem exists_completedDVR_relativeTameAbelianLift_at_geometricPoints
    [ConnectedSpace (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
    [IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    [IsNormalIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    [IsLocallyNoetherian (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    {F : Type} [Field F] [Algebra k F] (M : CurveModel k F) [IsNormalIntegral M.C]
    (e : M.C ≅ Limits.pullback c s) (j : Xₛ ⟶ M.C)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hSquare : b ≫ O.ι = j ≫ e.hom ≫ Limits.pullback.fst c s)
    {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ Xη) (y : Spec (.of Λ) ⟶ Xₛ) :
    let G := π₁ᵗ(M.toBase, j, y)
    ∃ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (fundamentalGroupHom b y v) =
        TopologicalAbelianization.mk G (tameProjection M.toBase j y v)) ∧
      ∀ v, (primaryQuotientPair p _ (r v)).1 = rₚ (fundamentalGroupHom O.ι (y ≫ b) v) := by
  intro G
  let y₀ := (Xₛ).genericExtensionMorphism (SeparableClosure (Xₛ).functionField)
  obtain ⟨u⟩ := nonempty_fiber_iso y₀ y
  let u₁ := fiberIsoPushAlong b y₀ y u
  let u₂ := fiberIsoPushAlong O.ι (y₀ ≫ b) (y ≫ b) u₁
  have hLift := exists_completedDVR_relativeTameAbelianLift_at_genericPoint
    R p c I O hO M e j hSquare x
  obtain ⟨r, rₚ, hr, hp⟩ := hLift
  let Eₜ := tameBasepointChange M.toBase j u
  let A := TopologicalAbelianization.congr Eₜ
  let Aₚ := AbelianProPQuotient.map p (ContinuousMonoidHom.toContinuousMonoidHom Eₜ)
  let r' := (ContinuousMonoidHom.toContinuousMonoidHom A).comp
    (r.comp (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut u₁).symm))
  let rₚ' := Aₚ.comp
    (rₚ.comp (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut u₂).symm))
  exact ⟨r', rₚ',
    relativeTameAbelianLift_repoint_closed M.toBase j b O.ι y₀ y u p r rₚ hr hp⟩

end AnabelianGeometry.WeightFiltration
