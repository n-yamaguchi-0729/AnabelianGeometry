/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperFiniteSpecialization
public import Nyll.EtaleFundamentalGroups.GaloisCovers.SpecializationActualFirstStage
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.StrictHenselianGaloisOpenCompactification
public import Nyll.ProCGroups.Abelian.SpecializationFirstStageResidual
public import Nyll.ProCGroups.Abelian.SigmaMixedMap

/-! # The finite mixed criterion on the proper geometric generic projection -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Kummer
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

section GeometricCover

variable (B K Ω : Type u) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [HenselianLocalRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
  [IsSepClosed (IsLocalRing.ResidueField B)]
  [Field K] [Field Ω] [IsSepClosed Ω] [Algebra B K] [IsFractionRing B K]
  [Algebra K Ω] [Algebra B Ω] [IsScalarTower B K Ω]
  (c : ℕ) [CharP (IsLocalRing.ResidueField B) c]
  {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
  (f : X ⟶ Spec (.of B))
  [IsProper f] [Smooth f] [GeometricallyConnected f]
  {E : Type u} [Field E] [IsSepClosed E]

local notation "η" => Spec.algebraMap B Ω
local notation "Xη" => pullback f η
local notation "aη" => pullback.fst f η
local notation "bη" => pullback.snd f η

variable (x : Spec (.of E) ⟶ Xη) (sigma : Set ℕ) (hc : c = 0 ∨ c ∉ sigma)

include K hc in
omit [GeometricallyConnected f] in
/-- Finite prime-to-characteristic quotients of a pointed geometric
generic cover descend along its actual projection to the proper model. -/
theorem properComplete_geometricCover_ker_le_sigmaResidual
    (V : FiniteEtale X) [IsGalois V] {W : Scheme.{u}}
    (a : W ⟶ V.left) (b : W ⟶ Xη) (h : IsPullback a b V.hom aη)
    (z : Spec (.of E) ⟶ W) :
    (fundamentalGroupHom a z).ker ≤
      proCResidualCore (FiniteGroupClass.sigmaGroup sigma) π₁ᵉᵗ(z) := by
  let hV : IsIntegral V.left := isIntegral_left_of_isConnected_finiteEtale V
  let : IsIntegral ((𝟭 Scheme).obj V.left) := hV
  let : IsFiniteEtale V.hom := V.prop
  let d := V.hom ≫ f
  let : IsProper d := inferInstanceAs (IsProper (V.hom ≫ f))
  let : Smooth d := inferInstanceAs (Smooth (V.hom ≫ f))
  let : GeometricallyConnected d := geometricallyConnected_of_strictHenselian_smoothProper d
  have hW : IsPullback a (b ≫ bη) d η := h.paste_vert (IsPullback.of_hasPullback f η)
  intro t ht
  apply (mem_proCResidualCore_iff_finite_quotients
    (FiniteGroupClass.sigmaGroup_fullFormation sigma) t).mpr
  intro Q hGroup hTop hDisc hQ χ _hq
  let : Finite Q := hQ.1
  have hχ : c = 0 ∨ Nat.Coprime (Nat.card Q) c := by
    rcases hc with hzero | hnot
    · exact Or.inl hzero
    · rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField B) c with hprime | hzero
      · exact Or.inr (hprime.coprime_iff_not_dvd.mpr (hQ.2 c hprime hnot)).symm
      · exact Or.inl hzero
  exact ker_smoothProper_geometricGeneric_le_finite_kernel_of_isPullback
    B K Ω c d a (b ≫ bη) hW z χ hχ ht

end GeometricCover

/-- The original proper geometric generic projection induces a mixed
map with the finite quotient criterion. -/
theorem properComplete_geometricGeneric_mixed_finiteCriterion
    (B K Ω : Type u) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [HenselianLocalRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [IsSepClosed (IsLocalRing.ResidueField B)]
    [Field K] [Field Ω] [IsSepClosed Ω] [Algebra B K] [IsFractionRing B K]
    [Algebra K Ω] [Algebra B Ω] [IsScalarTower B K Ω]
    (c : ℕ) [CharP (IsLocalRing.ResidueField B) c]
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    (f : X ⟶ Spec (.of B)) [IsProper f] [Smooth f] [GeometricallyConnected f]
    {E : Type u} [Field E] [IsSepClosed E]
    (x : Spec (.of E) ⟶ pullback f (Spec.algebraMap B Ω))
    (sigma : Set ℕ) (hc : c = 0 ∨ c ∉ sigma) :
    let η := Spec.algebraMap B Ω
    let a := pullback.fst f η
    let s : π₁ᵉᵗ(x) →ₜ* π₁ᵉᵗ(x ≫ a) := fundamentalGroupHom a x
    FiniteSpecializationFactorCriterion (MixedAbelianProSigma.map sigma s) := by
  let η := Spec.algebraMap B Ω
  let a := pullback.fst f η
  let b := pullback.snd f η
  let s : π₁ᵉᵗ(x) →ₜ* π₁ᵉᵗ(x ≫ a) := fundamentalGroupHom a x
  let : ConnectedSpace (pullback f η : Scheme) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := b)
  have hs : Function.Surjective s :=
    fundamentalGroupHom_smoothProper_fiberFst_surjective_of_strictHenselian B f η x
  refine finiteSpecializationFactorCriterion_of_firstStageResidual sigma s hs ?_
    (MixedAbelianProSigma.map sigma s) rfl
  intro U _
  apply restrictPreimage_ker_le_sigmaResidual_of_coverBaseChange a x hs U sigma
  intro V hV W p q h z
  exact properComplete_geometricCover_ker_le_sigmaResidual B K Ω c f sigma hc V p q h z

end AnabelianGeometry.WeightFiltration
