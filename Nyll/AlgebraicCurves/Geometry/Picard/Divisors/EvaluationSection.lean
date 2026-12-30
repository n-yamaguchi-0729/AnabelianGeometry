/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.FiniteFamily
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleRigidify
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoEvAppTensorUnit
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackSectionTransposeSectionEqZeroIff
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.ZeroSchemeIdealCompEq
public import Nyll.SchemeTheory.Modules.Invertible.Field
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank

/-! # The relative zero locus of an evaluation map from a base line -/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

namespace AlgebraicGeometry.RelPicard

open Scheme.Modules

/-- A line on the base disappears over any field-valued test point. -/
theorem forgetBaseLine {Y T Z : Scheme.{u}} {k : Type u} [Field k]
    {q : Y ⟶ T} {x : Spec (.of k) ⟶ T} {p : Z ⟶ Y} {r : Z ⟶ Spec (.of k)}
    (square : p ≫ q = r ≫ x) (M : Y.Modules) {N : T.Modules} (line : IsInvertible N) :
    Nonempty ((Scheme.Modules.pullback p).obj (M ⊗ (Scheme.Modules.pullback q).obj N) ≅
      (Scheme.Modules.pullback p).obj M) := by
  obtain ⟨unit⟩ := IsInvertible.nonempty_iso_tensorUnit_of_field k _ (line.pullback x)
  exact ⟨baseTwistIso square M N ≪≫
    whiskerLeftIso _ ((Scheme.Modules.pullback r).mapIso unit ≪≫ pullbackUnitIso r) ≪≫ ρ_ _⟩

/-- One global zero ideal, represented on each geometric fibre by a nonzero section
of the original line bundle. No choice of fibre trivialization enters the ideal. -/
theorem evaluationSection {R : Type u} [CommRing R] {C T : Scheme.{u}}
    (c : C ⟶ Spec (.of R)) (t : T ⟶ Spec (.of R)) {M : (pullback c t).Modules}
    (line : IsInvertible M)
    (rank : IsLocallyFreeOfRank 1 ((pushforward (pullback.snd c t)).obj M))
    (nz : ∀ {k : Type u} [Field k] (x : Spec (.of k) ⟶ T),
      (Scheme.Modules.pullback (mapOnProdOver c x rfl)).map
        ((pullbackPushforwardAdjunction (pullback.snd c t)).counit.app M) ≠ 0) :
    ∃ (N : T.Modules) (L : (pullback c t).Modules), IsInvertible N ∧ IsInvertible L ∧
      Nonempty (L ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj N) ∧
      ∃ s : 𝟙_ (pullback c t).Modules ⟶ L, ∀ {k : Type u} [Field k] (x : Spec (.of k) ⟶ T),
        ∃ σ : 𝟙_ (pullback c (x ≫ t)).Modules ⟶ (Scheme.Modules.pullback
          (mapOnProdOver c x rfl)).obj M,
          σ ≠ 0 ∧ zeroSchemeIdeal σ = (zeroSchemeIdeal s).comap (mapOnProdOver c x rfl) := by
  let q := pullback.snd c t
  let P := (pushforward q).obj M
  have hp := (isLocallyFreeOfRank_one_iff_isInvertible P).mp rank
  let A := (Scheme.Modules.pullback q).obj P
  have ha : IsInvertible A := hp.pullback q
  let v := (ihom.ev A).app (𝟙_ (pullback c t).Modules)
  have : IsIso v := ha.isIso_ev_app_tensorUnit
  let φ := (pullbackPushforwardAdjunction q).counit.app M
  let s := inv v ≫ φ ▷ Scheme.Modules.tensorDual A
  have hs : v ≫ s = φ ▷ Scheme.Modules.tensorDual A := IsIso.hom_inv_id_assoc _ _
  obtain ⟨a⟩ := IsInvertible.pullback_dual q hp
  let shift := whiskerLeftIso M a.symm
  have hl := line.tensor ha.dual.1
  refine ⟨Scheme.Modules.tensorDual P, _, hp.dual.1, hl, ⟨shift⟩, s, ?_⟩
  intro k _ x
  let p := mapOnProdOver c x (rfl : x ≫ t = _)
  obtain ⟨b⟩ := forgetBaseLine (isPullback_mapOnProdOver c x (rfl : x ≫ t = _)).w M hp.dual.1
  let changeLine := (Scheme.Modules.pullback p).mapIso shift ≪≫ b
  refine ⟨pullbackUnitHom p s ≫ changeLine.hom, ?_, ?_⟩
  · intro zero
    apply nz x
    apply (ha.pullbackSection_transposeSection_eq_zero_iff p φ s hs).mp
    exact (cancel_mono changeLine.hom).mp (zero.trans Limits.zero_comp.symm)
  · rw [zeroSchemeIdeal_comp_eq_of_isIso, hl.comap_zeroSchemeIdeal]

end AlgebraicGeometry.RelPicard
