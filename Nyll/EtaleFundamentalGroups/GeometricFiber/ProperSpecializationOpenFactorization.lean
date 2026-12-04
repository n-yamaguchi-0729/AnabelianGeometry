/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroupComposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison

/-! # Proper specialization along the relative open path -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u v

private theorem continuousConjAut_eqToIso_apply
    {Z : Scheme.{u}} {Ω : Type u} [Field Ω] {x y : Spec (.of Ω) ⟶ Z}
    (h : x = y) (w : π₁ᵉᵗ(x)) :
    continuousConjAut (eqToIso (congrArg fiber h)) w = h ▸ w := by
  subst y
  rfl

/-- The proper-fibre path induced by a relative open path gives the same
map into every abelian quotient of the proper total group. -/
theorem apply_properSpecialization_of_relativeOpen
    {X Y X' Y' U C : Scheme.{u}}
    (i : U ⟶ C) (a : X ⟶ U) (b : Y ⟶ U)
    (jη : X ⟶ X') (jₛ : Y ⟶ Y') (kη : X' ⟶ C) (kₛ : Y' ⟶ C)
    (he : a ≫ i = jη ≫ kη) (hs : b ≫ i = jₛ ≫ kₛ)
    {Ω Λ : Type u} [Field Ω] [Field Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)
    (t : fiber (x ≫ a) ≅ fiber (y ≫ b))
    {A : Type v} [CommGroup A] [TopologicalSpace A]
    (r : π₁ᵉᵗ((y ≫ b) ≫ i) →ₜ* A) :
    let he' : (x ≫ a) ≫ i = (x ≫ jη) ≫ kη :=
      (Category.assoc x a i).trans ((congrArg (x ≫ ·) he).trans (Category.assoc x jη kη).symm)
    let hs' : (y ≫ b) ≫ i = (y ≫ jₛ) ≫ kₛ :=
      (Category.assoc y b i).trans ((congrArg (y ≫ ·) hs).trans (Category.assoc y jₛ kₛ).symm)
    let te := eqToIso (congrArg fiber he')
    let ts := eqToIso (congrArg fiber hs')
    let t₀ := (pullbackFiberIso i (x ≫ a)).symm ≪≫
      Functor.isoWhiskerLeft (pullback i) t ≪≫ pullbackFiberIso i (y ≫ b)
    let T := te.symm ≪≫ t₀ ≪≫ ts
    ∀ (sp : π₁ᵉᵗ(x ≫ jη) →ₜ* π₁ᵉᵗ(y ≫ jₛ)),
      (∀ w, fundamentalGroupHom kₛ (y ≫ jₛ) (sp w) =
        continuousConjAut T (fundamentalGroupHom kη (x ≫ jη) w)) →
      ∀ v, r (fundamentalGroupHom i (y ≫ b) (continuousConjAut t (fundamentalGroupHom a x v))) =
        r ((continuousConjAut ts).symm
          (fundamentalGroupHom kₛ (y ≫ jₛ) (sp (fundamentalGroupHom jη x v)))) := by
  intro he' hs' te ts t₀ T sp hsp v
  let e := continuousConjAut te
  let d := continuousConjAut ts
  let g := continuousConjAut t₀
  let l := (r.comp (ContinuousMonoidHom.toContinuousMonoidHom g)).comp
    (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
  let w := fundamentalGroupHom jη x v
  let z := fundamentalGroupHom kη (x ≫ jη) w
  let c := fundamentalGroupFactorizationConjugator a i jη kη (a ≫ i) rfl he
    x ((x ≫ jη) ≫ kη) he' rfl
  have hc : e (fundamentalGroupHom i (x ≫ a) (fundamentalGroupHom a x v)) =
      MulAut.conj c z := by
    change continuousConjAut (eqToIso (congrArg fiber he')) _ = _
    rw [continuousConjAut_eqToIso_apply]
    exact fundamentalGroupHom_comp_conj_of_common_composite a i jη kη (a ≫ i) rfl he
      x ((x ≫ jη) ≫ kη) he' rfl v
  have hl : l (MulAut.conj c z) = l z := by
    change l (c * z * c⁻¹) = l z
    rw [map_mul, map_mul, map_inv, mul_comm (l c) (l z), mul_assoc, mul_inv_cancel, mul_one]
  have ht : continuousConjAut T z = d (g (e.symm z)) := by
    change (te.symm ≪≫ t₀ ≪≫ ts).conjAut z = _
    rw [Iso.trans_conjAut, Iso.trans_conjAut]
    rfl
  have hnat : g (fundamentalGroupHom i (x ≫ a) (fundamentalGroupHom a x v)) =
      fundamentalGroupHom i (y ≫ b) (continuousConjAut t (fundamentalGroupHom a x v)) :=
    fundamentalGroupHom_conjAut i (x ≫ a) (y ≫ b) t (fundamentalGroupHom a x v)
  calc
    _ = r (g (fundamentalGroupHom i (x ≫ a) (fundamentalGroupHom a x v))) :=
      congrArg r hnat.symm
    _ = l (e (fundamentalGroupHom i (x ≫ a) (fundamentalGroupHom a x v))) := by
      change _ = r (g (e.symm (e _)))
      rw [e.symm_apply_apply]
    _ = l z := (congrArg l hc).trans hl
    _ = _ := by
      change r (g (e.symm z)) = r (d.symm (fundamentalGroupHom kₛ (y ≫ jₛ) (sp w)))
      rw [hsp w, ht, d.symm_apply_apply]

end AlgebraicGeometry.FiniteEtale
