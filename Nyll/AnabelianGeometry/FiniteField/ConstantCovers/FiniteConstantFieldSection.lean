/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantFieldSection
public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian

/-!
# Common arithmetic labels on actual finite constant covers

Over a finite field the original infinite Galois group is commutative, so
the proved constant-cover comparison conjugation is trivial. The covering
section can therefore use the specified literal restriction equivalence,
simultaneously for every curve, with unchanged original quotient inclusion.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u v

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme.{u}} [ConnectedSpace X] (f : X ⟶ Spec (.of k))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
  {P : Type v} [Group P] [TopologicalSpace P]
  {π : P →ₜ* Gal(κ/k)} {G : OpenSubgroup Gal(κ/k)}
  (s : ArithmeticSection π G)
  (ρ : π₁ᵉᵗ(xi) →ₜ* P)
  (hπ : ∀ γ, π (ρ γ) = arithmeticFundamentalGroupHom k κ f xi γ)
  (hfix : E.fixingSubgroup = G.toSubgroup)
  (e : G ≃ₜ* Gal(κ/E))
  (he : ∀ (σ : G) (x : κ), e σ x = (σ : Gal(κ/k)) x)

omit [ConnectedSpace X] in
/-- The actual constant-cover arithmetic map restricts to the original
arithmetic map without a conjugation over a finite base field. -/
theorem finiteConstantFieldLift_arithmetic_restriction
    (γ : π₁ᵉᵗ(arithmeticConstantFieldLift k E κ f xi)) :
    (arithmeticFundamentalGroupHom E κ
      (Limits.pullback.fst (originalConstantFieldCover k E).hom f)
      (arithmeticConstantFieldLift k E κ f xi) γ).restrictScalars k =
      arithmeticFundamentalGroupHom k κ
        (((pullback f).obj (originalConstantFieldCover k E)).hom ≫ f)
        (arithmeticConstantFieldLift k E κ f xi) γ :=
  (arithmeticConstantFieldLift_qE_comparison k E κ f xi γ).1.trans
    (GaloisCohomology.galois_conjugation_eq_of_finite_base k κ _ _)

include hπ hfix he in
/-- The specified literal constant restriction labels construct a full section
on the actual constant cover, preserving its original quotient inclusion and
the original section image. The same `e` can be used on both sides of a marked
comparison. -/
theorem exists_finiteConstantCover_section_with_original_image :
    ∃ ρE : π₁ᵉᵗ(arithmeticConstantFieldLift k E κ f xi) →ₜ* arithmeticPreimage π G,
      (∀ γ, (ρE γ : P) = ρ (pointedFundamentalGroupHom
        ((pullback f).obj (originalConstantFieldCover k E)).hom
        (arithmeticConstantFieldLift k E κ f xi) xi
        (arithmeticConstantFieldLift_comp k E κ f xi) γ)) ∧
      (∀ γ, reparametrizedArithmetic π G e (ρE γ) =
        arithmeticFundamentalGroupHom E κ
          (Limits.pullback.fst (originalConstantFieldCover k E).hom f)
          (arithmeticConstantFieldLift k E κ f xi) γ) ∧
      ((s.reparametrizedSection e).hom.toMonoidHom.range).map
        (arithmeticPreimage π G).toSubgroup.subtype = s.hom.toMonoidHom.range := by
  obtain ⟨_, ρE, hinclude, -, -⟩ :=
    s.exists_constantCover_section_with_original_image k κ E f xi ρ hπ hfix e he
  refine ⟨ρE, hinclude, ?_, s.reparametrizedSection_range e⟩
  intro γ
  apply AlgEquiv.restrictScalars_injective k
  let g : G := restrictedArithmetic π G (ρE γ)
  have heval : (e g).restrictScalars k = g.val :=
    AlgEquiv.ext (he g)
  have hbase : π (ρE γ : P) = arithmeticFundamentalGroupHom k κ
      (((pullback f).obj (originalConstantFieldCover k E)).hom ≫ f)
      (arithmeticConstantFieldLift k E κ f xi) γ :=
    (congrArg π (hinclude γ)).trans ((hπ _).trans
      (arithmeticFundamentalGroupHom_pointed_comp k κ
        ((pullback f).obj (originalConstantFieldCover k E)).hom f
        (arithmeticConstantFieldLift k E κ f xi) xi
        (arithmeticConstantFieldLift_comp k E κ f xi) γ))
  exact heval.trans (hbase.trans
    (finiteConstantFieldLift_arithmetic_restriction k κ E f xi γ).symm)

end AnabelianGeometry.FiniteField.ArithmeticSection
