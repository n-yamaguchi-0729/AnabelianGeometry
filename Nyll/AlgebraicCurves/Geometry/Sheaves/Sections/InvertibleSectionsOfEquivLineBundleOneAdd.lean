/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
import Nyll.SchemeTheory.Affine.ClosedBaseChangeSections
import Nyll.SchemeTheory.Modules.Functoriality.ClosedImmersionUnit
import Nyll.SchemeTheory.Modules.Functoriality.ClosedImmersionUnitKernel
import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
import Nyll.SchemeTheory.Modules.Tensor.TensorSections
import Nyll.AlgebraicCurves.Geometry.Projective.ModulesProjectiveSections
import StacksCore.RingTheory.Nakayama
import StacksFrontier.RingTheory.Module.Projective.NilpotentIdeal

/-! # Lifting a trivialization across a nilpotent closed immersion

Lift the same unit section on both charts. The first lift also gives the
basis on their intersection. The second therefore has a unique coordinate
there, and its reduction is one.
-/

public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

section

variable {X Y : Scheme.{u}} {M : X.Modules} {p : Y ⟶ X} [IsClosedImmersion p]

omit [IsClosedImmersion p] in
private theorem restrictLift (e : 𝟙_ Y.Modules ≅ (Modules.pullback p).obj M)
    {U V : X.Opens} (i : V ≤ U) {s : Γ(M, U)}
    (hs : pullbackLocalSection p s = e.hom.app _ (unitSection _)) :
    pullbackLocalSection p (M.presheaf.map (homOfLE i).op s) = e.hom.app _ (unitSection _) := by
  rw [← map_homOfLE_pullbackLocalSection, hs]
  have nat : e.hom.app _ ((𝟙_ Y.Modules).presheaf.map (homOfLE (p.preimage_mono i)).op
      (unitSection (p ⁻¹ᵁ U))) =
      ((Modules.pullback p).obj M).presheaf.map (homOfLE (p.preimage_mono i)).op
        (e.hom.app _ (unitSection _)) :=
    PresheafOfModules.naturality_apply e.hom.val _ _
  rw [map_unitSection] at nat
  exact nat.symm

/-- A lift of the unit is already a basis before reduction. -/
private theorem basisOfLift (line : IsInvertible M)
    (e : 𝟙_ Y.Modules ≅ (Modules.pullback p).obj M)
    {U : X.Opens} (aff : IsAffineOpen U) (nil : IsNilpotent (RingHom.ker (p.app U).hom))
    {s : Γ(M, U)} (hs : pullbackLocalSection p s = e.hom.app _ (unitSection _)) :
    Function.Bijective (LinearMap.toSpanSingleton Γ(X, U) Γ(M, U) s) := by
  have : M.IsQuasicoherent := M.isQuasicoherent_of_locallyTrivial line.exists_trivialization
  have := invertible_affine_sections line ⟨U, aff⟩
  apply Module.Invertible.bijective_of_surjective
  apply LinearMap.surjective_of_surjective_comp_mkQ_of_isNilpotent (RingHom.ker (p.app U).hom)
    (LinearMap.toSpanSingleton Γ(X, U) Γ(M, U) s) nil
  intro y
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨v, hv⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app (p ⁻¹ᵁ U))).surjective
    (pullbackLocalSection p (show Γ(M, U) from x))
  obtain ⟨a, rfl⟩ := (smul_unitSection_bijective (U := p ⁻¹ᵁ U)).surjective v
  obtain ⟨b, rfl⟩ := p.app_surjective U aff a
  refine ⟨b, (Submodule.Quotient.eq _).mpr ?_⟩
  apply (pullbackUnit_app_eq_zero_iff_of_isClosedImmersion p M U aff _).mp
  change pullbackLocalSection p (b • s - x) = 0
  rw [pullbackLocalSection_sub, pullbackLocalSection_smul, hs, ← Hom.app_smul, hv, sub_self]

end

theorem exists_sectionsOf_equiv_lineBundle_one_add_of_pullback_quotient_isNilpotent
    {A : Type u} [CommRing A] (J : Ideal A) (hJ : IsNilpotent J)
    {X : Scheme.{u}} (c : X ⟶ Spec (.of A)) (𝒱 : X.TwoAffineOpenCover)
    {L : X.Modules} (hL : Scheme.Modules.IsInvertible L)
    (h : Nonempty ((Scheme.Modules.pullback
        (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))))).obj L ≅
      SheafOfModules.unit (Limits.pullback c (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        J)))).ringCatSheaf)) :
    ∃ (a : (𝒱.cover c).A01) (_ : a ∈ J.map (algebraMap A (𝒱.cover c).A01))
      (e0 : (𝒱.sectionsOf c L).M0 ≃ₗ[(𝒱.cover c).A0] (𝒱.cover c).A0)
      (e1 : (𝒱.sectionsOf c L).M1 ≃ₗ[(𝒱.cover c).A1] (𝒱.cover c).A1)
      (e01 : (𝒱.sectionsOf c L).M01 ≃ₗ[(𝒱.cover c).A01] (𝒱.cover c).A01),
      (∀ x, e01 ((𝒱.sectionsOf c L).r0 x) = (𝒱.cover c).ρ0 (e0 x)) ∧
      (∀ y, e01 ((𝒱.sectionsOf c L).r1 y) = (1 + a) * (𝒱.cover c).ρ1 (e1 y)) := by
  let φ := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let p := Limits.pullback.fst c (Spec.map φ)
  have : IsClosedImmersion (Spec.map φ) :=
    IsClosedImmersion.spec_of_surjective φ Ideal.Quotient.mk_surjective
  have : IsClosedImmersion p :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (IsPullback.of_hasPullback c (Spec.map φ)).flip inferInstance
  have : L.IsQuasicoherent := L.isQuasicoherent_of_locallyTrivial hL.exists_trivialization
  obtain ⟨triv⟩ := h
  let e : 𝟙_ (Limits.pullback c (Spec.map φ)).Modules ≅ (Modules.pullback p).obj L := triv.symm
  have kernel (U : X.Opens) (aff : IsAffineOpen U) :
      RingHom.ker (p.app U).hom = J.map (c.constToPresheaf.app (Opposite.op U)).hom := by
    have eq : RingHom.ker φ.hom = J := Ideal.mk_ker
    exact (c.ker_app_of_closed_baseChange _ p φ (IsPullback.of_hasPullback c (Spec.map φ))
      Ideal.Quotient.mk_surjective U aff).trans (congrArg (Ideal.map _) eq)
  have nil (U : X.Opens) (aff : IsAffineOpen U) : IsNilpotent (RingHom.ker (p.app U).hom) := by
    obtain ⟨n, hn⟩ := hJ
    refine ⟨n, ?_⟩
    rw [kernel U aff, ← Ideal.map_pow, hn, Submodule.zero_eq_bot, Ideal.map_bot,
      Submodule.zero_eq_bot]
  have lift (U : X.Opens) (aff : IsAffineOpen U) :
      ∃ s : Γ(L, U), pullbackLocalSection p s = e.hom.app _ (unitSection _) :=
    pullbackUnit_app_surjective_of_isClosedImmersion p L U aff (e.hom.app _ (unitSection _))
  obtain ⟨s, hs⟩ := lift _ 𝒱.isAffineOpen_U0
  obtain ⟨t, ht⟩ := lift _ 𝒱.isAffineOpen_U1
  let W := 𝒱.U0 ⊓ 𝒱.U1
  have left := restrictLift e (show W ≤ 𝒱.U0 from inf_le_left) hs
  have right := restrictLift e (show W ≤ 𝒱.U1 from inf_le_right) ht
  let l := LinearEquiv.ofBijective _
    (basisOfLift hL e 𝒱.isAffineOpen_U0 (nil _ 𝒱.isAffineOpen_U0) hs)
  let r := LinearEquiv.ofBijective _
    (basisOfLift hL e 𝒱.isAffineOpen_U1 (nil _ 𝒱.isAffineOpen_U1) ht)
  let w := LinearEquiv.ofBijective _
    (basisOfLift hL e 𝒱.isAffineOpen_inf (nil _ 𝒱.isAffineOpen_inf) left)
  obtain ⟨a, ha⟩ := w.surjective ((𝒱.sectionsOf c L).r1 t)
  change a • L.presheaf.map (homOfLE (show W ≤ 𝒱.U0 from inf_le_left)).op s =
    L.presheaf.map (homOfLE (show W ≤ 𝒱.U1 from inf_le_right)).op t at ha
  have reduce : p.app W a = 1 := by
    have eq := congrArg (fun m : Γ(L, W) => pullbackLocalSection p m) ha
    change pullbackLocalSection p (a • L.presheaf.map
      (homOfLE (show W ≤ 𝒱.U0 from inf_le_left)).op s) =
      pullbackLocalSection p (L.presheaf.map (homOfLE (show W ≤ 𝒱.U1 from inf_le_right)).op t) at eq
    rw [pullbackLocalSection_smul, left, right, ← Hom.app_smul] at eq
    apply (smul_unitSection_bijective (U := p ⁻¹ᵁ W)).injective
    dsimp only
    rw [one_smul]
    exact (ConcreteCategory.bijective_of_isIso (e.hom.app _)).injective eq
  have mem : a - 1 ∈ RingHom.ker (p.app W).hom := by
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    exact reduce
  rw [kernel W 𝒱.isAffineOpen_inf] at mem
  refine ⟨(a - 1 : Γ(X, W)), mem, l.symm, r.symm, w.symm, ?_, ?_⟩
  · intro x
    obtain ⟨b, rfl⟩ := l.surjective x
    erw [l.symm_apply_apply, LinearEquiv.symm_apply_eq]
    exact (𝒱.sectionsOf c L).r0_smul b s
  · intro y
    obtain ⟨b, rfl⟩ := r.surjective y
    erw [r.symm_apply_apply, add_sub_cancel, LinearEquiv.symm_apply_eq]
    change (𝒱.sectionsOf c L).r1 (b • t) =
      (a * (show Γ(X, W) from (𝒱.cover c).ρ1 b)) •
        L.presheaf.map (homOfLE (show W ≤ 𝒱.U0 from inf_le_left)).op s
    erw [(𝒱.sectionsOf c L).r1_smul, mul_comm a, mul_smul, ha]
    rfl

end AlgebraicGeometry.Scheme.Modules.IsInvertible
