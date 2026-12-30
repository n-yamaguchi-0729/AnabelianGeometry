/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.MetabelianOuterSchemeIsomorphism
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCongr

/-! # Geometric outer isomorphisms of curves over a fixed field -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory ProCGroups
open ProCGroups.Abelian.MixedAbelianProSigma ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.ArithmeticIsomorphisms

section ThreeStep

variable {P Q Γ : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group Γ] [TopologicalSpace Γ]
  (p : P →ₜ* Γ) (q : Q →ₜ* Γ)

/-- Reduce the given arithmetic isomorphism on the actual geometric third derived groups. -/
def OverQuotientEquiv.threeStep (e : OverQuotientEquiv (p).toMonoidHom (q).toMonoidHom) :
    OverQuotientEquiv (arithmeticThreeStepProjection p).toMonoidHom
      (arithmeticThreeStepProjection q).toMonoidHom :=
  ⟨arithmeticThreeStepCongr p q e.val e.property,
    arithmeticThreeStepCongr_over_base p q e.val e.property⟩

/-- A geometric conjugator reduces to a geometric conjugator in the three-step quotient. -/
theorem GeometricInnerRelated.threeStep
    {e f : OverQuotientEquiv (p).toMonoidHom (q).toMonoidHom}
    (h : GeometricInnerRelated e f) :
    GeometricInnerRelated (e.threeStep p q) (f.threeStep p q) := by
  obtain ⟨a, ha, h⟩ := h
  let mq := arithmeticThreeStepMk (q).toMonoidHom.ker
  refine ⟨mq a, ha, ?_⟩
  intro z
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticThirdDerived (p).toMonoidHom.ker) z
  change mq (f.val z) = mq a * mq (e.val z) * (mq a)⁻¹
  rw [h z, map_mul, map_mul, map_inv]

/-- The canonical map of marked geometric outer classes to the three-step classes. -/
def OuterEquiv.threeStep : OuterEquiv (p).toMonoidHom (q).toMonoidHom →
    OuterEquiv (arithmeticThreeStepProjection p).toMonoidHom
      (arithmeticThreeStepProjection q).toMonoidHom :=
  Quotient.map (OverQuotientEquiv.threeStep p q) (fun _ _ => GeometricInnerRelated.threeStep p q)

end ThreeStep

section Schemes

universe u

variable (k : Type u) [Field k] [CharZero k]
  {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  [GeometricallyConnected g]
  {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
  (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y)

local notation "p" => arithmeticFundamentalGroupHom k (AlgebraicClosure k) f x
local notation "q" => arithmeticFundamentalGroupHom k (AlgebraicClosure k) g y

/-- A base-linear scheme isomorphism induces a marked full outer class
modulo the geometric kernel. -/
def geometricOuterOfSchemeIso (I : X ≅ Y) (hI : I.hom ≫ g = f) :
    OuterEquiv (p).toMonoidHom (q).toMonoidHom := by
  let h := exists_arithmetic_groupEquiv_of_schemeIso k (AlgebraicClosure k) f g I hI x y
  exact OuterEquiv.mk ⟨h.choose, h.choose_spec.2⟩

/-- Every arithmetic-preserving comparison of the original fibre functors represents that class. -/
theorem geometricOuterOfSchemeIso_eq_mk (hfg : Field.FG k) (I : X ≅ Y) (hI : I.hom ≫ g = f)
    (e : OverQuotientEquiv (p).toMonoidHom (q).toMonoidHom)
    (t : fiber (x ≫ I.hom) ≅ fiber y)
    (he : ∀ a, e.val a = continuousConjAut t (fundamentalGroupHom I.hom x a)) :
    geometricOuterOfSchemeIso k f g x y I hI = OuterEquiv.mk e := by
  let h := exists_arithmetic_groupEquiv_of_schemeIso k (AlgebraicClosure k) f g I hI x y
  let e₀ : OverQuotientEquiv (p).toMonoidHom (q).toMonoidHom := ⟨h.choose, h.choose_spec.2⟩
  obtain ⟨t₀, ht₀⟩ := h.choose_spec.1
  change OuterEquiv.mk e₀ = OuterEquiv.mk e
  apply (OuterEquiv.mk_eq_mk_iff _ _).mpr
  let a := CategoryTheory.Aut.of (t₀.symm ≪≫ t)
  have hCenter : Subgroup.center Gal(AlgebraicClosure k/k) = ⊥ :=
    center_eq_bot_of_isAbFaithful (AbFaithfulness.finitelyGenerated_charZero_isAbFaithful k hfg)
  refine geometricInnerRelated_of_conjugate_of_center_eq_bot p q
    (arithmeticFundamentalGroupHom_surjective k (AlgebraicClosure k) g y) hCenter a ?_
  intro z
  rw [he z, ht₀ z]
  exact continuousConjAut_eq_conj t₀ t (fundamentalGroupHom I.hom x z)

/-- The canonical geometric three-step outer class of a base-linear scheme isomorphism. -/
def threeStepOuterOfSchemeIso (I : X ≅ Y) (hI : I.hom ≫ g = f) :
    OuterEquiv (arithmeticThreeStepProjection p).toMonoidHom
      (arithmeticThreeStepProjection q).toMonoidHom :=
  OuterEquiv.threeStep p q (geometricOuterOfSchemeIso k f g x y I hI)

end Schemes

end AnabelianGeometry.ArithmeticIsomorphisms
