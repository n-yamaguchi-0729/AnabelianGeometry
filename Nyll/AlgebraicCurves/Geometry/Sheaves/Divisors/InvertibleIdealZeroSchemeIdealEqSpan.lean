/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Sections.IhomSections
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleCoeffIdealLeIdealZeroSchemeIdealEq

public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnUniqueIhomEvalEq
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.OfUnitSectionSectionDualApp

/-! # A frame coordinate generates the vanishing ideal -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

theorem IsInvertible.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul
    {X : Scheme.{u}} {N : X.Modules} (hN : Scheme.Modules.IsInvertible N)
    {V : X.Opens} (Ω : Γ(N, V)) (hΩ : Scheme.Modules.IsFrameOn Ω V)
    (σ : 𝟙_ X.Modules ⟶ N) (c : Γ(X, V))
    (hσ : σ.app V (Scheme.Modules.toUnitSection V 1) = c • Ω)
    (U : X.affineOpens) (hUV : U.val ≤ V) :
    (Scheme.Modules.zeroSchemeIdeal σ).ideal U =
      Ideal.span {X.presheaf.map (homOfLE hUV).op c} := by
  let j := homOfLE hUV
  let p := N.presheaf.map j.op Ω
  let a := X.presheaf.map j.op c
  have hp : IsFrameOn p U.val := (hΩ.map j).mono hUV
  have point : σ.app U.val (unitSection U.val) = a • p := by
    have nat := NatTrans.naturality_apply σ.mapPresheaf j.op (unitSection V)
    rw [map_unitSection] at nat
    refine nat.trans ?_
    change N.presheaf.map j.op (σ.app V (toUnitSection V 1)) = _
    rw [hσ, Modules.map_smul]
  have eval (t : Γ(Modules.tensorDual N, U.val)) :
      ofUnitSection U.val ((sectionDual σ).app U.val t) =
        a * ofUnitSection U.val (ihomEval N (𝟙_ X.Modules) U.val p t) := by
    change ofUnitSection U.val ((MonoidalClosed.unitIsoSelf (𝟙_ X.Modules)).hom.app U.val
      (((MonoidalClosed.pre σ).app (𝟙_ X.Modules)).app U.val t)) = _
    rw [unitIsoSelf_hom_app, ihomEval_pre_app, point, ihomEval_smul_left, ofUnitSection_smul]
  obtain ⟨e⟩ := hp.nonempty_pullback_iso_unit U.val le_rfl le_rfl
  rw [((hN.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq σ).2 U (restrictIsoOfLE le_rfl e)).2]
  ext x
  rw [mem_coeffIdeal_iff_dual_image, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, eval t⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨t, ht⟩ := (hp.existsUnique_ihomEval_eq (toUnitSection U.val b)).exists
    exact ⟨t, (eval t).trans (by rw [ht, ofUnitSection_toUnitSection])⟩

open TopologicalSpace in
theorem IsInvertible.nonvanishing_in_frame {X : Scheme.{u}} {L : X.Modules}
    (line : IsInvertible L) (t : 𝟙_ X.Modules ⟶ L) {U : X.Opens}
    {s : Γ(L, U)} (basis : IsFrameOn s U) {f : Γ(X, U)}
    (eq : t.app U (unitSection U) = f • s) (x : X) (hx : x ∈ U) :
    x ∉ (zeroSchemeIdeal t).support ↔ x ∈ X.basicOpen f := by
  have ideal := line.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul s basis t f eq
  obtain ⟨A, aff, mem, sub⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hx
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨A, aff⟩) mem,
    ideal ⟨A, aff⟩ sub, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton, Scheme.basicOpen_res,
    Set.mem_compl_iff, not_not]
  exact ⟨fun h => h.2, fun h => ⟨mem, h⟩⟩

end AlgebraicGeometry.Scheme.Modules
