/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceEulerCharSectionsOfTensorEq
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorIEqZeroSchemeIdealEulerCharEq
public import Nyll.SchemeTheory.Sheaves.IdealSheafModule

/-! # Vanishing degree and nowhere vanishing sections -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open MonoidalCategory Stacks.Morphisms

theorem IsAlgEquivZero.eulerNumber_eq {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] (V : X.TwoAffineOpenCover)
    {M : X.Modules} (inv : Scheme.Modules.IsInvertible M) (zero : IsAlgEquivZero p M) :
    V.eulerNumber p M = V.eulerNumber p (𝟙_ _) :=
  (V.eulerNumber_iso p (ρ_ M).symm).trans
    (zero.eulerChar_sectionsOf_tensor_eq p V M (𝟙_ _) inv (Scheme.Modules.IsInvertible.unit _))

theorem trivial_of_eulerNumber_eq {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] [SmoothOfRelativeDimension 1 p]
    [IrreducibleSpace X] (V : X.TwoAffineOpenCover)
    {M : X.Modules} (inv : Scheme.Modules.IsInvertible M)
    (eq : V.eulerNumber p M = V.eulerNumber p (𝟙_ _))
    (σ : 𝟙_ X.Modules ⟶ M) (ne : σ ≠ 0) : Nonempty (M ≅ 𝟙_ X.Modules) := by
  let Z := Scheme.Modules.zeroSchemeIdeal σ
  let f := Z.subschemeι ≫ p
  obtain ⟨invertible, empty⟩ := RelEffCartierDiv.zeroRankOfEuler p inv σ ne V 0
    (by rw [Nat.cast_zero, add_zero]; exact eq)
  have free := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f 0
  obtain ⟨finite, flat, _⟩ :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation f).mp free
  have top : Z = ⊤ := by
    apply Z.support_eq_bot_iff.mp
    apply bot_unique
    intro x hx
    obtain ⟨y, _⟩ := Z.range_subschemeι.ge hx
    have pos := f.one_le_finrank_map y
    rw [(isFiniteLocallyFreeOfRank_iff_forall_finrank_eq f 0).mp empty] at pos
    omega
  obtain ⟨i, _⟩ := inv.exists_iso_invModule_zeroSchemeIdeal σ invertible
  exact ⟨i ≪≫ eqToIso (congrArg Scheme.IdealSheafData.invModule top) ≪≫
    Scheme.IdealSheafData.topInvModuleIso⟩

theorem IsAlgEquivZero.nonempty_iso_tensorUnit_of_ne_zero
    {k : Type u} [Field k] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
    [IsProper x] [SmoothOfRelativeDimension 1 x] [GeometricallyIrreducible x]
    (𝒱 : X.TwoAffineOpenCover) {L : X.Modules} (hL : Scheme.Modules.IsInvertible L)
    (h0 : IsAlgEquivZero x L) (s : 𝟙_ X.Modules ⟶ L) (hs : s ≠ 0) :
    Nonempty (L ≅ 𝟙_ X.Modules) := by
  have := GeometricallyIrreducible.irreducibleSpace_of_subsingleton (f := x)
  exact trivial_of_eulerNumber_eq x 𝒱 hL (h0.eulerNumber_eq x 𝒱 hL) s hs

end AlgebraicGeometry.RelPicard

end
