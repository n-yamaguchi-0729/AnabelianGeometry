/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionNeighborhoods
public import Nyll.ProCGroups.Abelian.ArithmeticRestriction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticConstantFieldCoverGroupTransport

/-!
# Arithmetic sections over their actual finite constant fields

Restriction to the arithmetic preimage and a change of labels construct a
full section with exactly the original image. For the actual constant-field
cover, the change of labels includes its proved comparison conjugator.
The resulting quotient map has the cover's own arithmetic map, and its
inclusion into the original quotient is unchanged.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u v w

section Restriction

variable {P : Type u} {Γ : Type v} {Γ' : Type w}
  [Group P] [Group Γ] [Group Γ']
  [TopologicalSpace P] [TopologicalSpace Γ] [TopologicalSpace Γ']
  (π : P →ₜ* Γ) (G : OpenSubgroup Γ)

variable {π G} (s : ArithmeticSection π G)

/-- Reparametrizing the section constructs a full section on the arithmetic
inverse image; it does not require a lift of the change of labels. -/
def reparametrizedSection (e : G ≃ₜ* Γ') :
    ArithmeticSection (reparametrizedArithmetic π G e) (⊤ : OpenSubgroup Γ') := by
  let hmem (g : (⊤ : OpenSubgroup Γ')) : π (s.hom (e.symm g.val)) ∈ G := by
    rw [s.over]
    exact (e.symm g.val).property
  exact
    { hom :=
      { toFun g := ⟨s.hom (e.symm g.val), hmem g⟩
        map_one' := Subtype.ext (by
          change s.hom (e.symm 1) = 1
          rw [map_one, map_one])
        map_mul' g h := Subtype.ext (by
          change s.hom (e.symm (g.val * h.val)) =
            s.hom (e.symm g.val) * s.hom (e.symm h.val)
          exact (congrArg s.hom (e.symm.map_mul g.val h.val)).trans
            (s.hom.map_mul (e.symm g.val) (e.symm h.val)))
        continuous_toFun :=
          (s.hom.continuous_toFun.comp
            (e.symm.continuous_toFun.comp continuous_subtypeVal)).subtype_mk hmem }
      over g := by
        change e (⟨π (s.hom (e.symm g.val)), hmem g⟩ : G) = g.val
        have h : (⟨π (s.hom (e.symm g.val)), hmem g⟩ : G) = e.symm g.val :=
          Subtype.ext (s.over (e.symm g.val))
        exact (congrArg e h).trans (e.apply_symm_apply g.val) }

/-- The reparametrized section retains its literal image in the original group. -/
theorem reparametrizedSection_range (e : G ≃ₜ* Γ') :
    ((s.reparametrizedSection e).hom.toMonoidHom.range).map
        (arithmeticPreimage π G).toSubgroup.subtype = s.hom.toMonoidHom.range := by
  ext x
  constructor
  · rintro ⟨y, ⟨g, rfl⟩, rfl⟩
    exact ⟨e.symm g.val, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨(s.reparametrizedSection e).hom ⟨e g, by trivial⟩, ⟨_, rfl⟩, ?_⟩
    change s.hom (e.symm (e g)) = s.hom g
    exact congrArg s.hom (e.symm_apply_apply g)

end Restriction

private def conjugationEquiv {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (c : H) : H ≃ₜ* H :=
  { MulAut.conj c with
    continuous_toFun := IsTopologicalGroup.continuous_conj c
    continuous_invFun := by
      change Continuous (fun x : H => c⁻¹ * x * c)
      simpa only [inv_inv] using IsTopologicalGroup.continuous_conj c⁻¹ }

section ConstantCover

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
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

include hπ hfix e he in
/-- The actual constant-field covering group maps into the original arithmetic
inverse image. A reparametrization by the proved comparison conjugator makes
this map compatible with the cover's own arithmetic projection over `E`.
The associated full section has exactly the original image in `P`. -/
theorem exists_constantCover_section_with_original_image :
    ∃ e' : G ≃ₜ* Gal(κ/E),
      ∃ ρE : π₁ᵉᵗ(arithmeticConstantFieldLift k E κ f xi) →ₜ* arithmeticPreimage π G,
        (∀ γ, (ρE γ : P) = ρ (pointedFundamentalGroupHom
          ((pullback f).obj (originalConstantFieldCover k E)).hom
          (arithmeticConstantFieldLift k E κ f xi) xi
          (arithmeticConstantFieldLift_comp k E κ f xi) γ)) ∧
        (∀ γ, reparametrizedArithmetic π G e' (ρE γ) =
          arithmeticFundamentalGroupHom E κ
            (Limits.pullback.fst (originalConstantFieldCover k E).hom f)
            (arithmeticConstantFieldLift k E κ f xi) γ) ∧
        ((s.reparametrizedSection e').hom.toMonoidHom.range).map
          (arithmeticPreimage π G).toSubgroup.subtype = s.hom.toMonoidHom.range := by
  let m := pointedFundamentalGroupHom
    ((pullback f).obj (originalConstantFieldCover k E)).hom
    (arithmeticConstantFieldLift k E κ f xi) xi
    (arithmeticConstantFieldLift_comp k E κ f xi)
  let z := arithmeticConstantFieldLift k E κ f xi ≫
    Limits.pullback.fst (originalConstantFieldCover k E).hom f
  let c := fieldExtensionComparisonConjugator k E κ z
  have hc : c ∈ G := by
    change c ∈ G.toSubgroup
    rw [← hfix]
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact fieldExtensionComparisonConjugator_constantLift_fixes k E κ f xi ⟨x, hx⟩
  let cG : G := ⟨c, hc⟩
  let e' := e.trans (conjugationEquiv (e cG))
  have hρ (γ : π₁ᵉᵗ(arithmeticConstantFieldLift k E κ f xi)) : ρ (m γ) ∈
      arithmeticPreimage π G := by
    change π (ρ (m γ)) ∈ G.toSubgroup
    rw [hπ, ← hfix]
    have hm : m γ ∈ m.toMonoidHom.range := ⟨γ, rfl⟩
    have hr := arithmeticConstantFieldLift_range_eq_comap_fixingSubgroup k κ E f xi
    change m.toMonoidHom.range = _ at hr
    have hm' := Eq.mp (congrArg
      (fun H : Subgroup π₁ᵉᵗ(xi) => m γ ∈ H) hr) hm
    exact hm'
  let ρE : π₁ᵉᵗ(arithmeticConstantFieldLift k E κ f xi) →ₜ* arithmeticPreimage π G :=
    { toMonoidHom := (ρ.toMonoidHom.comp m.toMonoidHom).codRestrict
        (arithmeticPreimage π G).toSubgroup hρ
      continuous_toFun := (ρ.continuous_toFun.comp m.continuous_toFun).subtype_mk _ }
  have he' (g : G) : (e g).restrictScalars k = g.val := by
    ext x
    exact he g x
  refine ⟨e', ρE, fun _ => rfl, ?_, s.reparametrizedSection_range e'⟩
  intro γ
  apply AlgEquiv.restrictScalars_injective k
  have hcompare := (arithmeticConstantFieldLift_qE_comparison k E κ f xi γ).1
  have hcomp := arithmeticFundamentalGroupHom_pointed_comp k κ
    ((pullback f).obj (originalConstantFieldCover k E)).hom f
    (arithmeticConstantFieldLift k E κ f xi) xi
    (arithmeticConstantFieldLift_comp k E κ f xi) γ
  let g : G := restrictedArithmetic π G (ρE γ)
  change ((e cG * e g * (e cG)⁻¹).restrictScalars k) = _
  calc
    ((e cG * e g * (e cG)⁻¹).restrictScalars k) = c * g.val * c⁻¹ := by
      have hinv := congrArg (fun a : Gal(κ/k) => a⁻¹) (he' cG)
      apply AlgEquiv.ext
      intro x
      have hx := DFunLike.congr_fun hinv x
      change ((e cG)⁻¹ : Gal(κ/E)) x = c⁻¹ x at hx
      change e cG (e g ((e cG)⁻¹ x)) = c (g.val (c⁻¹ x))
      exact (he cG _).trans
        ((congrArg c (he g _)).trans (congrArg (fun y => c (g.val y)) hx))
    _ = c * π (ρ (m γ)) * c⁻¹ := rfl
    _ = c * arithmeticFundamentalGroupHom k κ f xi (m γ) * c⁻¹ := by rw [hπ]
    _ = c * arithmeticFundamentalGroupHom k κ
        (((pullback f).obj (originalConstantFieldCover k E)).hom ≫ f)
        (arithmeticConstantFieldLift k E κ f xi) γ * c⁻¹ :=
      congrArg (fun a => c * a * c⁻¹) hcomp
    _ = _ := hcompare.symm

end ConstantCover

end AnabelianGeometry.FiniteField.ArithmeticSection
