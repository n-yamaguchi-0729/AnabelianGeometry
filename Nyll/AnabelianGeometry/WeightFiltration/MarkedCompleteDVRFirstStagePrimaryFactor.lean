/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRRelativeAbelian
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.FiniteAbelianQuotientCompactification

/-! # Compactifications of the first-stage covers of the same relative abelian lift -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Kummer EtaleFundamentalGroups.Tame NeronModelInfra GoodReductionJacobian
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

/-- The pointed finite covers of a relative abelian lift, with their
smooth proper compactifications and original marked boundaries. -/
abbrev HasSmoothProperQuotientCompactifications
    {B C : Scheme} [IsIntegral C] (c : C ⟶ B) (O : C.Opens) [Nonempty O]
    {K : Type} [Field K]
    (x : Spec (.of K) ⟶ (O : Scheme))
    {A : Type 1} [CommGroup A] [TopologicalSpace A] (r : π₁ᵉᵗ(x) →ₜ* A) : Prop :=
  letI : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  ∀ (D : Type 1) [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D]
    [Finite D] [DiscreteTopology D] (q : A →ₜ* D),
    Function.Surjective q →
    ∃ (V : FiniteEtale (O : Scheme)) (_ : IsGalois V) (w : (fiber x).obj V)
      (Z : Scheme) (nZ : Z ⟶ C) (jZ : V.left ⟶ Z) (JZ : Z.IdealSheafData) (_ : IsIntegral Z),
      MulAction.stabilizer (Aut (fiber x)) w = (q.comp r).ker ∧
      IsNormalIntegral Z ∧ IsFinite nZ ∧ IsPullback jZ V.hom nZ O.ι ∧
      IsOpenImmersion jZ ∧ Set.range jZ = (JZ.support : Set Z)ᶜ ∧
      SmoothOfRelativeDimension 1 (nZ ≫ c) ∧ IsProper (nZ ≫ c) ∧
      GeometricallyConnected (nZ ≫ c) ∧ IsFiniteEtale (JZ.subschemeι ≫ nZ ≫ c)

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
/-- One lift of the closed tame abelianization defines all the first-stage
covers. Every finite quotient of that lift has a pointed cover with a
smooth proper compactification and finite étale boundary. The same
lift has its primary factor through the proper relative curve. -/
theorem exists_markedCompleteDVR_firstStage_compactifications_with_primary_factor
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
      (∀ v : Aut (fiber (y ≫ b)), (primaryQuotientPair p _ (r v)).1 =
        rₚ (fundamentalGroupHom O.ι (y ≫ b) v)) ∧
      HasSmoothProperQuotientCompactifications c O (y ≫ b) r := by
  intro Vₛ b hInt hNorm hNoeth j hOpen hQc hQs hSquare ε J₀ hPic hSmooth hProper
    J hFinite m i₀ hDistinct hRange k y t G
  have hLift := exists_markedCompleteDVR_relativeTameAbelianLift_with_proper_primary
    R p c I O hO x M e j hSquare hPic m i₀ hDistinct hRange t
  obtain ⟨r, rₚ, hr, hₚ⟩ := hLift
  refine ⟨r, rₚ, hr, hₚ, ?_⟩
  intro D hGroup hTop hTopGroup hDFin hDDisc q hq
  have hsurj : Function.Surjective (q.comp r) := by
    intro d
    obtain ⟨z, rfl⟩ := hq d
    obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_mk G z
    obtain ⟨v, rfl⟩ := tameProjection_surjective M.toBase j y w
    exact ⟨fundamentalGroupHom b y v, congrArg q (hr v)⟩
  exact exists_finiteAbelianQuotient_smoothProper_markedCompactification
    (.of R) p C c I O hO (y ≫ b) r q hsurj rₚ hₚ

end AnabelianGeometry.WeightFiltration
