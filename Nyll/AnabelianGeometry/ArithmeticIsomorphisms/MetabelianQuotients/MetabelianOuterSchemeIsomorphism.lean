/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.Basic
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsomorphism
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Faithful
public import Nyll.GaloisCohomology.FieldTheory.AbFaithfulness.FinitelyGeneratedCharZero
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticMetabelianCongruence
public import Nyll.AnabelianGeometry.CuspidalInertia.ArithmeticMetabelianCuspAction

/-!
# The natural geometric pro-p metabelian outer class of a scheme isomorphism

The original arithmetic marking is preserved by both geometric reductions.
The induced quotient map keeps the original scheme-induced map on arithmetic
representatives. Over a finitely generated characteristic-zero field, every
marked fiber comparison for the same scheme isomorphism yields the same class
modulo the actual target geometric kernel.
-/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma

namespace ProCGroups.ProC

universe u v

variable {P Q : Type u} {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (p : ℕ) [Fact p.Prime]
    (qP : P →ₜ* Γ) (qQ : Q →ₜ* Γ)
    [CompactSpace qP.toMonoidHom.ker] [CompactSpace qQ.toMonoidHom.ker]

/-- An arithmetic equivalence over the common base carries the geometric pro-p kernel
onto the target kernel. -/
theorem arithmeticProPKernel_map_eq
    (e : P ≃ₜ* Q) (he : ∀ x, qQ (e x) = qP x) :
    (arithmeticProPKernel p qP.toMonoidHom.ker).map e.toMonoidHom =
      arithmeticProPKernel p qQ.toMonoidHom.ker := by
  let d := kernelContinuousMulEquiv e qP.toMonoidHom qQ.toMonoidHom he
  let f := ContinuousMonoidHom.toContinuousMonoidHom d
  let g := ContinuousMonoidHom.toContinuousMonoidHom d.symm
  apply le_antisymm
  · rintro y ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨d x, map_proCResidualCore_le_of_continuousMonoidHom
      (FiniteGroupClass.pGroup_hereditary p) f ⟨x, hx, rfl⟩, rfl⟩
  · rintro y ⟨z, hz, rfl⟩
    exact ⟨(d.symm z).val, ⟨d.symm z,
      map_proCResidualCore_le_of_continuousMonoidHom
        (FiniteGroupClass.pGroup_hereditary p) g ⟨z, hz, rfl⟩, rfl⟩,
      congrArg Subtype.val (d.apply_symm_apply z)⟩

/-- An arithmetic equivalence over the common base induces an equivalence of the
arithmetic quotients by the geometric pro-p kernels. -/
def arithmeticProPCongr
    (e : P ≃ₜ* Q) (he : ∀ x, qQ (e x) = qP x) :
    ArithmeticProPQuotient p qP.toMonoidHom.ker ≃ₜ*
      ArithmeticProPQuotient p qQ.toMonoidHom.ker :=
  QuotientGroup.congrₜ (arithmeticProPKernel p qP.toMonoidHom.ker)
    (arithmeticProPKernel p qQ.toMonoidHom.ker) e (arithmeticProPKernel_map_eq p qP qQ e he)

/-- The original arithmetic equivalence induces an equivalence between the actual
geometric pro-p metabelian quotients over the same base. -/
noncomputable def arithmeticProPMetabelianCongr
    (e : P ≃ₜ* Q) (he : ∀ x, qQ (e x) = qP x) :
    ArithmeticProPMetabelianQuotient p qP ≃ₜ* ArithmeticProPMetabelianQuotient p qQ := by
  refine arithmeticMetabelianCongr (arithmeticProPCongr p qP qQ e he)
    (arithmeticProPProjection p qP) (arithmeticProPProjection p qQ) ?_
  intro x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticProPKernel p qP.toMonoidHom.ker) x
  exact he a

/-- The induced map of arithmetic quotients is evaluated by the original map
on every representative. -/
theorem arithmeticProPMetabelianCongr_apply_mk
    (e : P ≃ₜ* Q) (he : ∀ x, qQ (e x) = qP x) (x : P) :
    arithmeticProPMetabelianCongr p qP qQ e he (arithmeticProPMetabelianMk p qP x) =
      arithmeticProPMetabelianMk p qQ (e x) := rfl

/-- Every class in the actual arithmetic pro-p metabelian quotient has an
original arithmetic representative. -/
theorem arithmeticProPMetabelianMk_surjective :
    Function.Surjective (arithmeticProPMetabelianMk p qP) :=
  (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)

end ProCGroups.ProC

namespace AnabelianGeometry.ArithmeticIsomorphisms

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale ProCGroups.FiniteStepSolvableQuotients

universe u v

section Quotients

variable {P Q : Type u} {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (p : ℕ) [Fact p.Prime]
    (qP : P →ₜ* Γ) (qQ : Q →ₜ* Γ)
    [CompactSpace qP.toMonoidHom.ker] [CompactSpace qQ.toMonoidHom.ker]

/-- Geometric pro-p metabelianization of a marked isomorphism retains the
original arithmetic marking. -/
noncomputable def OverQuotientEquiv.proPMetabelian
    (e : OverQuotientEquiv qP.toMonoidHom qQ.toMonoidHom) :
    OverQuotientEquiv (arithmeticProPMetabelianProjection p qP).toMonoidHom
      (arithmeticProPMetabelianProjection p qQ).toMonoidHom := by
  refine ⟨arithmeticProPMetabelianCongr p qP qQ e.val e.property, ?_⟩
  intro x
  obtain ⟨a, rfl⟩ := arithmeticProPMetabelianMk_surjective p qP x
  exact e.property a

/-- Geometric conjugation of marked representatives descends to conjugation
by the image of that same original geometric element. -/
theorem GeometricInnerRelated.proPMetabelian
    {e f : OverQuotientEquiv qP.toMonoidHom qQ.toMonoidHom}
    (h : GeometricInnerRelated e f) :
    GeometricInnerRelated (e.proPMetabelian p qP qQ) (f.proPMetabelian p qP qQ) := by
  obtain ⟨c, hc, hconj⟩ := h
  let j := arithmeticProPMetabelianMk p qQ
  refine ⟨j c, hc, ?_⟩
  intro x
  obtain ⟨a, rfl⟩ := arithmeticProPMetabelianMk_surjective p qP x
  change j (f.val a) = j c * j (e.val a) * (j c)⁻¹
  rw [hconj, map_mul, map_mul, map_inv]

omit [IsTopologicalGroup P] [T2Space P] [IsTopologicalGroup Q] [T2Space Q]
  [CompactSpace qP.toMonoidHom.ker] [CompactSpace qQ.toMonoidHom.ker] in
/-- If the arithmetic quotient has trivial center, two marked representatives
differing by full conjugation already differ by geometric conjugation. -/
theorem geometricInnerRelated_of_conjugate_of_center_eq_bot
    {e f : OverQuotientEquiv qP.toMonoidHom qQ.toMonoidHom}
    (hsurj : Function.Surjective qQ) (hcenter : Subgroup.center Γ = ⊥) (c : Q)
    (hconj : ∀ a : P, f.val a = c * e.val a * c⁻¹) :
    GeometricInnerRelated e f := by
  have hc : qQ c ∈ Subgroup.center Γ := by
    apply Subgroup.mem_center_iff.mpr
    intro σ
    obtain ⟨a, rfl⟩ := hsurj.comp e.val.surjective σ
    have h := congrArg qQ (hconj a)
    rw [map_mul, map_mul, map_inv] at h
    have hlabel : qQ (e.val a) = qQ (f.val a) := (e.property a).trans (f.property a).symm
    calc
      qQ (e.val a) * qQ c = (qQ c * qQ (e.val a) * (qQ c)⁻¹) * qQ c :=
        congrArg (fun b : Γ => b * qQ c) (hlabel.trans h)
      _ = qQ c * qQ (e.val a) := by group
  exact ⟨c, Subgroup.mem_bot.mp (hcenter ▸ hc), hconj⟩

end Quotients

section Schemes

local instance compactSchemeIsoArithmeticKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

variable (k : Type u) [Field k] [CharZero k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [GeometricallyConnected g]
    (I : X ≅ Y) (hI : I.hom ≫ g = f)
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y)
    (p : ℕ) [Fact p.Prime]

/-- A scheme isomorphism over the base field induces a class in the actual
arithmetic pro-p metabelian outer isomorphisms. -/
noncomputable def proPMetabelianOuterOfSchemeIso :
    let qP := arithmeticFundamentalGroupHom k (AlgebraicClosure k) f x
    let qQ := arithmeticFundamentalGroupHom k (AlgebraicClosure k) g y
    OuterEquiv (arithmeticProPMetabelianProjection p qP).toMonoidHom
      (arithmeticProPMetabelianProjection p qQ).toMonoidHom := by
  intro qP qQ
  let h := exists_arithmetic_groupEquiv_of_schemeIso k (AlgebraicClosure k) f g I hI x y
  let e : OverQuotientEquiv qP.toMonoidHom qQ.toMonoidHom := ⟨h.choose, h.choose_spec.2⟩
  exact OuterEquiv.mk (e.proPMetabelian p qP qQ)

/-- Every marked fiber comparison realizing the same scheme isomorphism gives
its same geometric outer class after the two geometric reductions. -/
theorem proPMetabelianOuterOfSchemeIso_eq_mk (hfg : Field.FG k) :
    let qP := arithmeticFundamentalGroupHom k (AlgebraicClosure k) f x
    let qQ := arithmeticFundamentalGroupHom k (AlgebraicClosure k) g y
    ∀ (e : OverQuotientEquiv qP.toMonoidHom qQ.toMonoidHom)
      (t : fiber (x ≫ I.hom) ≅ fiber y),
      (∀ a, e.val a = continuousConjAut t (fundamentalGroupHom I.hom x a)) →
      proPMetabelianOuterOfSchemeIso k f g I hI x y p =
        OuterEquiv.mk (e.proPMetabelian p qP qQ) := by
  intro qP qQ e t he
  let h := exists_arithmetic_groupEquiv_of_schemeIso k (AlgebraicClosure k) f g I hI x y
  let e₀ : OverQuotientEquiv qP.toMonoidHom qQ.toMonoidHom := ⟨h.choose, h.choose_spec.2⟩
  obtain ⟨t₀, ht₀⟩ := h.choose_spec.1
  change OuterEquiv.mk (e₀.proPMetabelian p qP qQ) = OuterEquiv.mk (e.proPMetabelian p qP qQ)
  apply (OuterEquiv.mk_eq_mk_iff _ _).mpr
  apply GeometricInnerRelated.proPMetabelian
  let c := Aut.of (t₀.symm ≪≫ t)
  have hcenter : Subgroup.center Gal(AlgebraicClosure k/k) = ⊥ :=
    center_eq_bot_of_isAbFaithful
      (AbFaithfulness.finitelyGenerated_charZero_isAbFaithful k hfg)
  refine geometricInnerRelated_of_conjugate_of_center_eq_bot qP qQ
    (arithmeticFundamentalGroupHom_surjective k (AlgebraicClosure k) g y) hcenter c ?_
  intro a
  rw [he a, ht₀ a]
  exact continuousConjAut_eq_conj t₀ t (fundamentalGroupHom I.hom x a)

end Schemes

end AnabelianGeometry.ArithmeticIsomorphisms
