/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.FullOuterSchemeIsomorphism
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.MetabelianOuterSchemeIsomorphism

/-!
# Composition of the natural marked metabelian scheme isomorphisms

The comparison first uses the full outer class of the same scheme
isomorphism. Surjectivity and center-freeness of the arithmetic quotient
turn full inner equivalence between marked representatives into geometric
inner equivalence. Both reductions commute with composition on original
representatives.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.FiniteEtale ProCGroups ProCGroups.ProC
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u v

section Compositions

variable {P Q R : Type u} {Γ : Type v}
    [Group Γ] [TopologicalSpace Γ]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
    (p : ℕ) [Fact p.Prime]
    (qP : P →ₜ* Γ) (qQ : Q →ₜ* Γ) (qR : R →ₜ* Γ)
    [CompactSpace qP.toMonoidHom.ker] [CompactSpace qQ.toMonoidHom.ker]
    [CompactSpace qR.toMonoidHom.ker]

/-- The actual two geometric reductions preserve composition of the original
marked maps. -/
theorem OverQuotientEquiv.proPMetabelian_trans
    (e : OverQuotientEquiv qP.toMonoidHom qQ.toMonoidHom)
    (f : OverQuotientEquiv qQ.toMonoidHom qR.toMonoidHom) :
    (e.trans f).proPMetabelian p qP qR =
      (e.proPMetabelian p qP qQ).trans (f.proPMetabelian p qQ qR) := by
  apply Subtype.ext
  apply ContinuousMulEquiv.ext
  intro x
  obtain ⟨a, rfl⟩ := arithmeticProPMetabelianMk_surjective p qP x
  change arithmeticProPMetabelianCongr p qP qR (e.trans f).val (e.trans f).property
      (arithmeticProPMetabelianMk p qP a) =
    arithmeticProPMetabelianCongr p qQ qR f.val f.property
      (arithmeticProPMetabelianCongr p qP qQ e.val e.property
        (arithmeticProPMetabelianMk p qP a))
  rw [arithmeticProPMetabelianCongr_apply_mk, arithmeticProPMetabelianCongr_apply_mk,
    arithmeticProPMetabelianCongr_apply_mk]
  rfl

end Compositions

/-- The reduction of the original marked identity is the retained identity. -/
theorem OverQuotientEquiv.proPMetabelian_refl
    {P : Type u} {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    (p : ℕ) [Fact p.Prime] (q : P →ₜ* Γ) [CompactSpace q.toMonoidHom.ker] :
    (OverQuotientEquiv.refl q.toMonoidHom).proPMetabelian p q q =
      OverQuotientEquiv.refl (arithmeticProPMetabelianProjection p q).toMonoidHom := by
  apply Subtype.ext
  apply ContinuousMulEquiv.ext
  intro x
  obtain ⟨a, rfl⟩ := arithmeticProPMetabelianMk_surjective p q x
  exact arithmeticProPMetabelianCongr_apply_mk p q q _ _ a

section FullClass

variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y) (I : X ≅ Y)

/-- A fundamental group equivalence computed by a fibre comparison
represents the full outer class of the scheme isomorphism. -/
theorem fullOuterOfSchemeIso_eq_of_fiberComparison
    (e : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y)) (t : fiber (x ≫ I.hom) ≅ fiber y)
    (he : ∀ a, e a = continuousConjAut t (fundamentalGroupHom I.hom x a)) :
    FullOuterEquiv.ofSchemeIso x y I = FullOuterEquiv.mk e := by
  rw [FullOuterEquiv.ofSchemeIso_eq_mk x y I (pullbackFiberIso I.hom x ≪≫ t)]
  apply congrArg FullOuterEquiv.mk
  apply ContinuousMulEquiv.ext
  intro a
  rw [FullOuterEquiv.schemeIsoGroupEquiv_apply, he]
  simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
  rfl

end FullClass

section Schemes

local instance compactSchemeCompositionArithmeticKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

variable (k : Type u) [Field k] [CharZero k]
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) [GeometricallyConnected g]
    (I : X ≅ Y) (hI : I.hom ≫ g = f)
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y)
    (p : ℕ) [Fact p.Prime]

/-- Any marked representative in the full outer class of the original scheme
isomorphism computes the same geometric metabelian outer class. -/
theorem proPMetabelianOuterOfSchemeIso_eq_mk_of_fullClass (hfg : Field.FG k) :
    let qP := arithmeticFundamentalGroupHom k (AlgebraicClosure k) f x
    let qQ := arithmeticFundamentalGroupHom k (AlgebraicClosure k) g y
    ∀ e : OverQuotientEquiv qP.toMonoidHom qQ.toMonoidHom,
      FullOuterEquiv.mk e.val = FullOuterEquiv.ofSchemeIso x y I →
      proPMetabelianOuterOfSchemeIso k f g I hI x y p =
        OuterEquiv.mk (e.proPMetabelian p qP qQ) := by
  intro qP qQ e he
  obtain ⟨u, ⟨t, ht⟩, hlabel⟩ :=
    exists_arithmetic_groupEquiv_of_schemeIso k (AlgebraicClosure k) f g I hI x y
  let e₀ : OverQuotientEquiv qP.toMonoidHom qQ.toMonoidHom := ⟨u, hlabel⟩
  have h₀ := proPMetabelianOuterOfSchemeIso_eq_mk k f g I hI x y p hfg e₀ t ht
  have hfull₀ := fullOuterOfSchemeIso_eq_of_fiberComparison x y I u t ht
  have hh : FullOuterEquiv.mk e₀.val = FullOuterEquiv.mk e.val := hfull₀.symm.trans he.symm
  obtain ⟨c, hc⟩ := (FullOuterEquiv.mk_eq_mk_iff _ _).mp hh
  have hcenter : Subgroup.center Gal(AlgebraicClosure k/k) = ⊥ :=
    center_eq_bot_of_isAbFaithful
      (AbFaithfulness.finitelyGenerated_charZero_isAbFaithful k hfg)
  have hrel := geometricInnerRelated_of_conjugate_of_center_eq_bot qP qQ
    (arithmeticFundamentalGroupHom_surjective k (AlgebraicClosure k) g y) hcenter c hc
  exact h₀.trans ((OuterEquiv.mk_eq_mk_iff _ _).mpr (hrel.proPMetabelian p qP qQ))

/-- The original scheme identity induces the geometric metabelian identity class. -/
theorem proPMetabelianOuterOfSchemeIso_refl
    [GeometricallyConnected f] (hfg : Field.FG k) :
    let qP := arithmeticFundamentalGroupHom k (AlgebraicClosure k) f x
    proPMetabelianOuterOfSchemeIso k f f (Iso.refl X) (Category.id_comp f) x x p =
      OuterEquiv.refl (arithmeticProPMetabelianProjection p qP).toMonoidHom := by
  intro qP
  have hfull : FullOuterEquiv.mk (OverQuotientEquiv.refl qP.toMonoidHom).val =
      FullOuterEquiv.ofSchemeIso x x (Iso.refl X) :=
    (FullOuterEquiv.ofSchemeIso_refl x).symm
  rw [proPMetabelianOuterOfSchemeIso_eq_mk_of_fullClass k f f (Iso.refl X)
    (Category.id_comp f) x x p hfg (OverQuotientEquiv.refl qP.toMonoidHom) hfull,
    OverQuotientEquiv.proPMetabelian_refl]
  rfl

variable
    {Z : Scheme.{u}} [ConnectedSpace Z] (h : Z ⟶ Spec (.of k)) [GeometricallyConnected h]
    (J : Y ≅ Z) (hJ : J.hom ≫ h = g)
    {Ω'' : Type u} [Field Ω''] [IsSepClosed Ω''] (z : Spec (.of Ω'') ⟶ Z)

/-- Composition of actual scheme isomorphisms induces composition in the
marked arithmetic pro-p metabelian outer classes. -/
theorem proPMetabelianOuterOfSchemeIso_trans (hfg : Field.FG k) :
    proPMetabelianOuterOfSchemeIso k f h (I ≪≫ J)
      (by rw [Iso.trans_hom, Category.assoc, hJ, hI]) x z p =
    OuterEquiv.trans (proPMetabelianOuterOfSchemeIso k f g I hI x y p)
      (proPMetabelianOuterOfSchemeIso k g h J hJ y z p) := by
  let qP := arithmeticFundamentalGroupHom k (AlgebraicClosure k) f x
  let qQ := arithmeticFundamentalGroupHom k (AlgebraicClosure k) g y
  let qR := arithmeticFundamentalGroupHom k (AlgebraicClosure k) h z
  obtain ⟨a, ⟨t, ht⟩, ha⟩ :=
    exists_arithmetic_groupEquiv_of_schemeIso k (AlgebraicClosure k) f g I hI x y
  obtain ⟨b, ⟨u, hu⟩, hb⟩ :=
    exists_arithmetic_groupEquiv_of_schemeIso k (AlgebraicClosure k) g h J hJ y z
  let eI : OverQuotientEquiv qP.toMonoidHom qQ.toMonoidHom := ⟨a, ha⟩
  let eJ : OverQuotientEquiv qQ.toMonoidHom qR.toMonoidHom := ⟨b, hb⟩
  have hII := fullOuterOfSchemeIso_eq_of_fiberComparison x y I a t ht
  have hJJ := fullOuterOfSchemeIso_eq_of_fiberComparison y z J b u hu
  have hr : FullOuterEquiv.mk (eI.trans eJ).val = FullOuterEquiv.ofSchemeIso x z (I ≪≫ J) := by
    change OuterEquiv.trans (FullOuterEquiv.mk a) (FullOuterEquiv.mk b) = _
    rw [← hII, ← hJJ, ← FullOuterEquiv.ofSchemeIso_trans]
  have hhI := proPMetabelianOuterOfSchemeIso_eq_mk k f g I hI x y p hfg eI t ht
  have hhJ := proPMetabelianOuterOfSchemeIso_eq_mk k g h J hJ y z p hfg eJ u hu
  have hh : (I ≪≫ J).hom ≫ h = f := by rw [Iso.trans_hom, Category.assoc, hJ, hI]
  rw [hhI, hhJ, proPMetabelianOuterOfSchemeIso_eq_mk_of_fullClass
    k f h (I ≪≫ J) hh x z p hfg (eI.trans eJ) hr,
    OverQuotientEquiv.proPMetabelian_trans p qP qQ qR]
  rfl

end Schemes

end AnabelianGeometry.ArithmeticIsomorphisms
