/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.TamePGroupProperExtension
public import Nyll.EtaleFundamentalGroups.GeometricFiber.EquivariantFiberCoverIso
public import Nyll.EtaleFundamentalGroups.GaloisCovers.Basic
public import Nyll.EtaleFundamentalGroups.FiniteEtale.ProperCompleteFiniteEtale

/-! # The characteristic-primary factor is a proper lift -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory CategoryTheory.PreGaloisCategory Limits

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

/-- Connectedness descends from any nonempty pointed base change between
connected schemes, by the original actions on the same geometric fibre. -/
theorem isConnected_of_isConnected_pointedPullback
    {S T : Scheme} [ConnectedSpace S] [ConnectedSpace T]
    (b : S ⟶ T) {Ω : Type} [Field Ω] [IsSepClosed Ω] (basePoint : Spec (.of Ω) ⟶ S)
    (V : FiniteEtale T) [IsConnected ((pullback b).obj V)] : IsConnected V := by
  let P := (pullback b).obj V
  let E := pointedPullbackFiberEquiv b basePoint (basePoint ≫ b) rfl V
  let : Nonempty ((fiber (basePoint ≫ b)).obj V) :=
    ⟨E (Classical.choice (inferInstance : Nonempty ((fiber basePoint).obj P)))⟩
  let : MulAction.IsPretransitive (Aut (fiber (basePoint ≫ b)))
      ((fiber (basePoint ≫ b)).obj V) := by
    constructor
    intro v v'
    obtain ⟨g, hg⟩ :=
      MulAction.exists_smul_eq (Aut (fiber basePoint)) (E.symm v) (E.symm v')
    refine ⟨fundamentalGroupHom b basePoint g, ?_⟩
    have h := (pointedPullbackFiberEquiv_smul b basePoint (basePoint ≫ b) rfl V g (E.symm v)).symm
    change fundamentalGroupHom b basePoint g • E (E.symm v) = E (g • E.symm v) at h
    rw [E.apply_symm_apply] at h
    exact h.trans ((congrArg E hg).trans (E.apply_symm_apply v'))
  exact FiberFunctor.isConnected_of_isPretransitive (fiber (basePoint ≫ b)) V

/-- An actual pullback between connected schemes detects the Galois property
whenever its automorphism map is bijective. -/
theorem isGalois_of_isGalois_pointedPullback_of_fullyFaithful
    {S T : Scheme} [ConnectedSpace S] [ConnectedSpace T]
    (b : S ⟶ T) {Ω : Type} [Field Ω] [IsSepClosed Ω] (basePoint : Spec (.of Ω) ⟶ S)
    (V : FiniteEtale T) [IsGalois ((pullback b).obj V)] (F : (pullback b).FullyFaithful) :
    IsGalois V := by
  let : IsConnected V := isConnected_of_isConnected_pointedPullback b basePoint V
  let P := (pullback b).obj V
  let E := pointedPullbackFiberEquiv b basePoint (basePoint ≫ b) rfl V
  have hC := (isGalois_iff_card_aut_eq_card_fiber (fiber basePoint) P).mp inferInstance
  exact (isGalois_iff_card_aut_eq_card_fiber (fiber (basePoint ≫ b)) V).mpr
    ((Nat.card_congr (F.autMulEquivOfFullyFaithful V).toEquiv).trans
      (hC.trans (Nat.card_congr E)))

/-- The two iterated base changes along an original commuting square
yield isomorphic actual finite étale covers. -/
def iteratedPullbackIso_of_commSq
    {U₀ U X₀ X : Scheme} (b : U₀ ⟶ U) (j : U ⟶ X) (j₀ : U₀ ⟶ X₀) (d : X₀ ⟶ X)
    (hs : b ≫ j = j₀ ≫ d) (P : FiniteEtale X) :
    (pullback b).obj ((pullback j).obj P) ≅
      (pullback j₀).obj ((pullback d).obj P) :=
  ((MorphismProperty.Over.pullbackComp
      (P := @IsFiniteEtale) (Q := ⊤) b j).app P).symm ≪≫
    (MorphismProperty.Over.pullbackCongr (P := @IsFiniteEtale) (Q := ⊤) hs).app P ≪≫
    (MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤) j₀ d).app P

/-- A residue-prime-to integer is a unit on the original local base. -/
theorem isUnit_natCast_of_coprime_residueChar
    (B : Type) [CommRing B] [IsLocalRing B]
    (p n : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField B) p]
    (h : Nat.Coprime p n) : IsUnit (n : B) :=
  (IsLocalRing.residue_ne_zero_iff_isUnit (n : B)).mp (by
    rw [map_natCast]
    exact fun hz ↦ (Nat.Prime.coprime_iff_not_dvd Fact.out).mp h
      ((CharP.cast_eq_zero_iff (IsLocalRing.ResidueField B) p n).mp hz))

end AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The original tame characteristic-primary cover lifts as the restriction
of a proper finite étale cover, once the actual proper closed-fibre pullback
has its proved essential surjectivity. The resulting cover is identified on
the original open through the literal commuting specialization square. -/
theorem exists_properFactor_of_tamePrimary
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {U₀ U X : Scheme}
    [IsIntegral U₀] [IsNormalIntegral U₀] [IsLocallyNoetherian U₀]
    (j₀ : U₀ ⟶ M.C) [IsOpenImmersion j₀] [QuasiCompact j₀] [QuasiSeparated j₀]
    (b : U₀ ⟶ U) (j : U ⟶ X) (d : M.C ⟶ X) (hs : b ≫ j = j₀ ≫ d)
    [(FiniteEtale.pullback d).EssSurj]
    (R : FiniteEtale U₀) [IsGalois R] (hR : Tame.IsTame M.toBase j₀ R)
    (p : ℕ) [Fact p.Prime] [CharP K p] (hP : IsPGroup p (Aut R)) :
    ∃ P : FiniteEtale X,
      Nonempty ((FiniteEtale.pullback b).obj ((FiniteEtale.pullback j).obj P) ≅ R) := by
  obtain ⟨P₀, ⟨e₀⟩⟩ := exists_proper_finiteEtale_extension_of_isTame_isPGroup M j₀ R hR p hP
  obtain ⟨P, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (FiniteEtale.pullback d) P₀
  exact ⟨P, ⟨FiniteEtale.iteratedPullbackIso_of_commSq b j j₀ d hs P ≪≫
    (FiniteEtale.pullback j₀).mapIso e ≪≫ e₀⟩⟩

end EtaleFundamentalGroups
