/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRRelativePrimary
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRTamePrimeToSpecialization
public import Nyll.ProCGroups.Abelian.PrimaryQuotientSplitting

/-! # Lifting the full tame abelian monodromy of the closed fibre -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Tame NeronModelInfra GoodReductionJacobian
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem exists_relativeAbelianLift_of_primary_pair
    {S T H G : Type u}
    [Group S] [Group T] [Group H] [Group G]
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace H] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (p : ℕ) [Fact p.Prime]
    (s : S →ₜ* T) (g : T →ₜ* H) (q : S →ₜ* G)
    (rₚ : H →ₜ* AbelianProPQuotient p G)
    (r₀ : T →ₜ* AbelianProSigmaQuotient (({p} : Set ℕ)ᶜ) G)
    (hp : ∀ v, rₚ (g (s v)) = AbelianProPQuotient.mk p G (q v))
    (h₀ : ∀ v, r₀ (s v) = AbelianProSigmaQuotient.mk (({p} : Set ℕ)ᶜ) G (q v)) :
    ∃ r : T →ₜ* TopologicalAbelianization G,
      (∀ v, r (s v) = TopologicalAbelianization.mk G (q v)) ∧
      ∀ v, (primaryQuotientPair p (TopologicalAbelianization G) (r v)).1 = rₚ (g v) := by
  let A := TopologicalAbelianization G
  have : TotallyDisconnectedSpace A :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  let u := primaryQuotientPairEquiv p A
  let r := (ContinuousMonoidHom.toContinuousMonoidHom u.symm).comp ((rₚ.comp g).prod r₀)
  refine ⟨r, ?_, ?_⟩
  · intro v
    apply u.injective
    change u (u.symm (rₚ (g (s v)), r₀ (s v))) = u (TopologicalAbelianization.mk _ (q v))
    rw [u.apply_symm_apply]
    exact Prod.ext (hp v) (h₀ v)
  · intro v
    change (u (u.symm (rₚ (g v), r₀ v))).1 = rₚ (g v)
    rw [u.apply_symm_apply]

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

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
variable [ConnectedSpace (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
  {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c))

local notation "g" => Limits.pullback.snd η (O.ι ≫ c)

include I hO p in
/-- The full abelian tame monodromy of the closed fibre lifts to the
relative open. The characteristic-primary map factors through the
proper model, and the complementary map is the original prime-to
comparison. The two lifts recover the same tame projection on the fibre. -/
theorem exists_markedCompleteDVR_relativeTameAbelianLift_with_proper_primary
    {F : Type} [Field F] [Algebra (IsLocalRing.ResidueField R) F]
    (M : CurveModel (IsLocalRing.ResidueField R) F) [IsNormalIntegral M.C]
    (e : M.C ≅ Limits.pullback c s) :
    let Vₛ := Limits.pullback s (O.ι ≫ c)
    let b : Vₛ ⟶ (O : Scheme) := Limits.pullback.snd s (O.ι ≫ c)
    ∀ [IsIntegral Vₛ] [IsNormalIntegral Vₛ] [IsLocallyNoetherian Vₛ]
      (j : Vₛ ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j],
    b ≫ O.ι = j ≫ e.hom ≫ Limits.pullback.fst c s →
    ∀ {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c},
    RelPicard.RepresentsRelSubPic c ε (RelPicard.algEquivZeroCut c ε) D →
    ∀ [Smooth D.toBase] [IsProper D.toBase]
      {J : Type} [Finite J] (m : J → SchemeHomOver (𝟙 (Spec (.of R))) c), J →
    (∀ i j, i ≠ j → Disjoint (Set.range (m i).val) (Set.range (m j).val)) →
    (Set.range O.ι)ᶜ = ⋃ i, Set.range (m i).val →
    let k := SeparableClosure Vₛ.functionField
    let y : Spec (.of k) ⟶ Vₛ := Vₛ.genericExtensionMorphism k
    (fiber (x ≫ g) ≅ fiber (y ≫ b)) →
    let G := π₁ᵗ(M.toBase, j, y)
    ∃ (r : Aut (fiber (y ≫ b)) →ₜ* TopologicalAbelianization G)
      (rₚ : Aut (fiber ((y ≫ b) ≫ O.ι)) →ₜ* AbelianProPQuotient p G),
      (∀ v : Aut (fiber y), r (fundamentalGroupHom b y v) =
        TopologicalAbelianization.mk G (tameProjection M.toBase j y v)) ∧
      ∀ v : Aut (fiber (y ≫ b)), (primaryQuotientPair p _ (r v)).1 =
        rₚ (fundamentalGroupHom O.ι (y ≫ b) v) := by
  intro Vₛ b hInt hNorm hNoeth j hOpen hQc hQs hSquare ε D hPic hSmooth hProper
    J hFinite m i₀ hDistinct hRange k y t G
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  have hPrimary := exists_proper_relativeTameCharacteristicPrimary
    (R := ↥R) (C := C) (U := (O : Scheme)) (Uₛ := Vₛ) p c M e j b O.ι hSquare
  obtain ⟨rₚ, hrₚ⟩ := hPrimary
  let sigma : Set ℕ := ({p} : Set ℕ)ᶜ
  have hpSigma : p ∉ sigma := fun hmem => hmem (Set.mem_singleton p)
  obtain ⟨q, _, hq, _⟩ := exists_markedCompleteDVR_tameAbelianPrimeToSpecialization
    R p c I O hO x y M.toBase j hPic i₀ m hDistinct hRange t sigma hpSigma
  let r₀ := (ContinuousMonoidHom.toContinuousMonoidHom q.symm).comp
    (AbelianProSigmaQuotient.mk sigma (Aut (fiber (y ≫ b))))
  have hr₀ (v : Aut (fiber y)) :
      r₀ (fundamentalGroupHom b y v) =
        AbelianProSigmaQuotient.mk sigma G (tameProjection M.toBase j y v) := by
    change q.symm (AbelianProSigmaQuotient.mk sigma _ (fundamentalGroupHom b y v)) = _
    rw [← hq v, q.symm_apply_apply]
  obtain ⟨r, hr, hcomp⟩ := exists_relativeAbelianLift_of_primary_pair p
    (fundamentalGroupHom b y) (fundamentalGroupHom O.ι (y ≫ b))
    (tameProjection M.toBase j y) rₚ r₀ hrₚ hr₀
  exact ⟨r, rₚ, hr, hcomp⟩

include I hO p in
/-- The full abelian tame monodromy of the closed fibre lifts to the
relative open. The characteristic-primary map factors through the
proper model, and the complementary map is the original prime-to
comparison. The two lifts recover the same tame projection on the fibre. -/
theorem exists_markedCompleteDVR_relativeTameAbelianLift
    {F : Type} [Field F] [Algebra (IsLocalRing.ResidueField R) F]
    (M : CurveModel (IsLocalRing.ResidueField R) F) [IsNormalIntegral M.C]
    (e : M.C ≅ Limits.pullback c s) :
    let Vₛ := Limits.pullback s (O.ι ≫ c)
    let b : Vₛ ⟶ (O : Scheme) := Limits.pullback.snd s (O.ι ≫ c)
    ∀ [IsIntegral Vₛ] [IsNormalIntegral Vₛ] [IsLocallyNoetherian Vₛ]
      (j : Vₛ ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j],
    b ≫ O.ι = j ≫ e.hom ≫ Limits.pullback.fst c s →
    ∀ {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c},
    RelPicard.RepresentsRelSubPic c ε (RelPicard.algEquivZeroCut c ε) D →
    ∀ [Smooth D.toBase] [IsProper D.toBase]
      {J : Type} [Finite J] (m : J → SchemeHomOver (𝟙 (Spec (.of R))) c), J →
    (∀ i j, i ≠ j → Disjoint (Set.range (m i).val) (Set.range (m j).val)) →
    (Set.range O.ι)ᶜ = ⋃ i, Set.range (m i).val →
    let k := SeparableClosure Vₛ.functionField
    let y : Spec (.of k) ⟶ Vₛ := Vₛ.genericExtensionMorphism k
    (fiber (x ≫ g) ≅ fiber (y ≫ b)) →
    ∃ r : Aut (fiber (y ≫ b)) →ₜ* TopologicalAbelianization (π₁ᵗ(M.toBase, j, y)),
      ∀ v : Aut (fiber y), r (fundamentalGroupHom b y v) =
        TopologicalAbelianization.mk _ (tameProjection M.toBase j y v) := by
  intro Vₛ b hInt hNorm hNoeth j hOpen hQc hQs hSquare ε D hPic hSmooth hProper
    J hFinite m i₀ hDistinct hRange k y t
  obtain ⟨r, _, hr, _⟩ := exists_markedCompleteDVR_relativeTameAbelianLift_with_proper_primary
    R p c I O hO x M e j hSquare hPic m i₀ hDistinct hRange t
  exact ⟨r, hr⟩

end AnabelianGeometry.WeightFiltration
