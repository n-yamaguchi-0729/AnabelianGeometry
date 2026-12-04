module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.MetabelianOuterSchemeIsoComposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison

/-! # Exact changes of points for the geometric metabelian outer map -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

local instance compactPointChangeKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- The scheme-induced outer class commutes with the specified marked
changes of the original source and target points. -/
theorem proPMetabelianOuterOfSchemeIso_change_points
    (k : Type u) [Field k] [CharZero k] (hfg : Field.FG k)
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [GeometricallyConnected g]
    (I : X ≅ Y) (hI : I.hom ≫ g = f) (p : ℕ) [Fact p.Prime]
    {Ω Ω' Λ Λ' : Type u}
    [Field Ω] [Field Ω'] [Field Λ] [Field Λ']
    [IsSepClosed Ω] [IsSepClosed Ω'] [IsSepClosed Λ] [IsSepClosed Λ']
    (x : Spec (.of Ω) ⟶ X) (x' : Spec (.of Ω') ⟶ X)
    (y : Spec (.of Λ) ⟶ Y) (y' : Spec (.of Λ') ⟶ Y)
    (s : fiber x ≅ fiber x') (t : fiber y ≅ fiber y') :
    let q := arithmeticFundamentalGroupHom k (AlgebraicClosure k) f x
    let q' := arithmeticFundamentalGroupHom k (AlgebraicClosure k) f x'
    let r := arithmeticFundamentalGroupHom k (AlgebraicClosure k) g y
    let r' := arithmeticFundamentalGroupHom k (AlgebraicClosure k) g y'
    ∀ (hs : ∀ z, q' (continuousConjAut s z) = q z)
      (ht : ∀ z, r' (continuousConjAut t z) = r z),
      let eX : OverQuotientEquiv q.toMonoidHom q'.toMonoidHom := ⟨continuousConjAut s, hs⟩
      let eY : OverQuotientEquiv r.toMonoidHom r'.toMonoidHom := ⟨continuousConjAut t, ht⟩
      (OuterEquiv.mk (eX.proPMetabelian p q q')).trans
          (proPMetabelianOuterOfSchemeIso k f g I hI x' y' p) =
        (proPMetabelianOuterOfSchemeIso k f g I hI x y p).trans
          (OuterEquiv.mk (eY.proPMetabelian p r r')) := by
  intro q q' r r' hs ht eX eY
  obtain ⟨d, ⟨w, hw⟩, hd⟩ :=
    exists_arithmetic_groupEquiv_of_schemeIso k (AlgebraicClosure k) f g I hI x y
  let e : OverQuotientEquiv q.toMonoidHom r.toMonoidHom := ⟨d, hd⟩
  let e' := (eX.symm.trans e).trans eY
  let U := (pullbackFiberIso I.hom x).symm ≪≫
    Functor.isoWhiskerLeft (pullback I.hom) s ≪≫ pullbackFiberIso I.hom x'
  let w' := U.symm ≪≫ w ≪≫ t
  have hnew (z : Aut (fiber x')) : e'.val z =
      continuousConjAut w' (fundamentalGroupHom I.hom x' z) := by
    let z₀ := s.symm.conjAut z
    have hz : s.conjAut z₀ = z := s.conjAut.apply_symm_apply z
    have hU : U.conjAut (fundamentalGroupHom I.hom x z₀) =
        fundamentalGroupHom I.hom x' z :=
      (fundamentalGroupHom_conjAut I.hom x x' s z₀).trans
        (congrArg (fundamentalGroupHom I.hom x') hz)
    have hU' : U.symm.conjAut (fundamentalGroupHom I.hom x' z) =
        fundamentalGroupHom I.hom x z₀ := by
      apply U.conjAut.injective
      exact (U.conjAut.apply_symm_apply _).trans hU.symm
    have he : e'.val z = t.conjAut (w.conjAut (fundamentalGroupHom I.hom x z₀)) :=
      congrArg t.conjAut (hw z₀)
    refine he.trans ?_
    change t.conjAut (w.conjAut (fundamentalGroupHom I.hom x z₀)) =
      (U.symm ≪≫ w ≪≫ t).conjAut (fundamentalGroupHom I.hom x' z)
    rw [Iso.trans_conjAut, Iso.trans_conjAut, hU']
  have hcomp : eX.trans e' = e.trans eY := by
    change eX.trans ((eX.symm.trans e).trans eY) = e.trans eY
    rw [← OverQuotientEquiv.trans_assoc, ← OverQuotientEquiv.trans_assoc,
      OverQuotientEquiv.self_trans_symm, OverQuotientEquiv.refl_trans]
  have hOld := proPMetabelianOuterOfSchemeIso_eq_mk k f g I hI x y p hfg e w hw
  have hNew := proPMetabelianOuterOfSchemeIso_eq_mk k f g I hI x' y' p hfg e' w' hnew
  rw [hOld, hNew]
  change OuterEquiv.mk ((eX.proPMetabelian p q q').trans (e'.proPMetabelian p q' r')) =
    OuterEquiv.mk ((e.proPMetabelian p q r).trans (eY.proPMetabelian p r r'))
  rw [← OverQuotientEquiv.proPMetabelian_trans, ← OverQuotientEquiv.proPMetabelian_trans, hcomp]

end AnabelianGeometry.ArithmeticIsomorphisms
