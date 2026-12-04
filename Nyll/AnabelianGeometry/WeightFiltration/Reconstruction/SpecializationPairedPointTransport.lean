/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryCompactificationSquare
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedAbelianSpecializationRepoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedComposition

/-! # The same relative abelian specialization on two pairs of pointed charts -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem fibreEq_conjAut
    {U : Scheme.{u}} {Ω : Type u} [Field Ω] {x y : Spec (.of Ω) ⟶ U}
    (h : x = y) (z : π₁ᵉᵗ(x)) : (eqToIso (congrArg fiber h)).conjAut z = h ▸ z := by
  subst y
  rfl

/-- A change of generic chart over the same relative open changes its pointed
map by the comparison induced by that chart. The path in the relative open
is transported through the actual equality of point maps. -/
theorem relativeGenericFundamentalGroupHom_along_chartIso
    {W W' U : Scheme.{u}} (a : W ⟶ U) (a' : W' ⟶ U)
    (J : W' ≅ W) (hJ : J.hom ≫ a = a')
    {Ω : Type u} [Field Ω] (x' : Spec (.of Ω) ⟶ W') :
    let x := x' ≫ J.hom
    let h : x ≫ a = x' ≫ a' :=
      (Category.assoc x' J.hom a).trans (congrArg (x' ≫ ·) hJ)
    let E := pointedFundamentalGroupEquivOfIso J x' x rfl
    ∀ z, (eqToIso (congrArg fiber h)).conjAut (fundamentalGroupHom a x (E z)) =
      fundamentalGroupHom a' x' z := by
  intro x h E z
  rw [fibreEq_conjAut h]
  exact fundamentalGroupHom_comp_of_eq J.hom a a' hJ.symm x' h z

/-- The originally supplied abelian lift and its proper primary coordinate can
be used at the descended generic chart and at the canonical closed point. The
new relative path is compatible with the original one, and the specialization
on full abelianizations is induced by the same two lifts. -/
theorem exists_repointedRelativeAbelianSpecialization_of_genericChart
    {k : Type u} [Field k] {Z V U C W W' : Scheme.{u}} [IsIntegral Z] [IsIntegral V]
    (c : Z ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : V ⟶ Z) [IsOpenImmersion j] (b : V ⟶ U) (i : U ⟶ C)
    (a : W ⟶ U) (a' : W' ⟶ U) (J : W' ≅ W) (hJ : J.hom ≫ a = a')
    {Ω Λ Λ' : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    [Field Λ'] [IsSepClosed Λ'] (x' : Spec (.of Ω) ⟶ W')
    (y : Spec (.of Λ) ⟶ V) (y' : Spec (.of Λ') ⟶ V)
    (s : fiber y ≅ fiber y') (p : ℕ) [Fact p.Prime] :
    let x := x' ≫ J.hom
    let G := π₁ᵗ(c, j, y)
    let G' := π₁ᵗ(c, j, y')
    let E := pointedFundamentalGroupEquivOfIso J x' x rfl
    let B := TopologicalAbelianization.congr (tameBasepointChange c j s)
    ∀ (t : fiber (x ≫ a) ≅ fiber (y ≫ b))
      (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ i) →ₜ* AbelianProPQuotient p G),
      (∀ z, r (fundamentalGroupHom b y z) =
        TopologicalAbelianization.mk G (tameProjection c j y z)) →
      (∀ z, (primaryQuotientPair p _ (r z)).1 =
        rₚ (fundamentalGroupHom i (y ≫ b) z)) →
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    let f := TopologicalAbelianization.lift (r.comp α)
    ∃ (t' : fiber (x' ≫ a') ≅ fiber (y' ≫ b))
      (r' : π₁ᵉᵗ(y' ≫ b) →ₜ* TopologicalAbelianization G')
      (rₚ' : π₁ᵉᵗ((y' ≫ b) ≫ i) →ₜ* AbelianProPQuotient p G'),
      (∀ z, r' (fundamentalGroupHom b y' z) =
        TopologicalAbelianization.mk G' (tameProjection c j y' z)) ∧
      (∀ z, (primaryQuotientPair p _ (r' z)).1 =
        rₚ' (fundamentalGroupHom i (y' ≫ b) z)) ∧
      let α' := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t')).comp
        (fundamentalGroupHom a' x')
      let f' := TopologicalAbelianization.lift (r'.comp α')
      ∀ z, f' z = B (f (TopologicalAbelianization.congr E z)) := by
  intro x G G' E B t r rₚ hr hp α f
  let h : x ≫ a = x' ≫ a' := (Category.assoc x' J.hom a).trans (congrArg (x' ≫ ·) hJ)
  let e := eqToIso (congrArg fiber h)
  let s₁ := fiberIsoPushAlong b y y' s
  let s₂ := fiberIsoPushAlong i (y ≫ b) (y' ≫ b) s₁
  let t' := e.symm ≪≫ (t ≪≫ s₁)
  let r' := (ContinuousMonoidHom.toContinuousMonoidHom B).comp
    (r.comp (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut s₁).symm))
  let rₚ' := (AbelianProPQuotient.map p
    (ContinuousMonoidHom.toContinuousMonoidHom (tameBasepointChange c j s))).comp
    (rₚ.comp (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut s₂).symm))
  obtain ⟨hr', hp'⟩ := relativeTameAbelianLift_repoint_closed c j b i y y' s p r rₚ hr hp
  refine ⟨t', r', rₚ', hr', hp', ?_⟩
  intro α' f' z
  obtain ⟨u, rfl⟩ := TopologicalAbelianization.surjective_mk (π₁ᵉᵗ(x')) z
  have he : e.conjAut (fundamentalGroupHom a x (E u)) = fundamentalGroupHom a' x' u :=
    relativeGenericFundamentalGroupHom_along_chartIso a a' J hJ x' u
  rw [TopologicalAbelianization.congr_apply_mk]
  change B (r ((continuousConjAut s₁).symm (t'.conjAut (fundamentalGroupHom a' x' u)))) =
    B (r (t.conjAut (fundamentalGroupHom a x (E u))))
  rw [← he]
  simp only [t', Iso.trans_conjAut]
  change B (r ((continuousConjAut s₁).symm (s₁.conjAut (t.conjAut
    ((continuousConjAut e).symm ((continuousConjAut e) (fundamentalGroupHom a x (E u)))))))) = _
  rw [(continuousConjAut e).symm_apply_apply]
  exact congrArg (fun z => B (r z))
    ((continuousConjAut s₁).symm_apply_apply (t.conjAut (fundamentalGroupHom a x (E u))))

end AnabelianGeometry.WeightFiltration
