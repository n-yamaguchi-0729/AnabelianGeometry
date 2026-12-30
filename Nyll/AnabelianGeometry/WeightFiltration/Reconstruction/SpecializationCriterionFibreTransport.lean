/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CommutativeSquare
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison
public import Nyll.EtaleFundamentalGroups.GaloisCategories.EquivalenceFunctoriality
public import Nyll.ProCGroups.Abelian.SigmaMixedMap
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationFiniteCriterionTransport

/-! # Finite specialization criteria through actual geometric fibre comparisons -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

/-- A commuting square of actual source and target group comparisons
transports the finite quotient criterion. This also applies when only
the mixed quotients of the geometric groups are identified. -/
theorem finiteSpecializationFactorCriterion_of_comparisonSquare
    {G H G' H' : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
    (s : G →ₜ* H) (S : G' →ₜ* H') (E : G ≃ₜ* G') (F : H ≃ₜ* H')
    (h : ∀ x, S (E x) = F (s x)) (hc : FiniteSpecializationFactorCriterion s) :
    FiniteSpecializationFactorCriterion S := by
  let m := s.comp (ContinuousMonoidHom.ofClass E.symm)
  have hS : S = (ContinuousMonoidHom.ofClass F).comp m := by
    apply ContinuousMonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := E.surjective z
    change S (E x) = F (s (E.symm (E x)))
    rw [E.symm_apply_apply]
    exact h x
  rw [hS]
  exact finiteSpecializationFactorCriterion_postcomp_equiv m F
    (finiteSpecializationFactorCriterion_comp_equiv s E.symm hc)

private theorem mixed_finiteCriterion_comp_equiv
    {G H G' H' : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
    [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [CompactSpace H']
    (sigma : Set ℕ) (s : G →ₜ* H) (E : G' ≃ₜ* G) (F : H ≃ₜ* H')
    (h : FiniteSpecializationFactorCriterion (MixedAbelianProSigma.map sigma s)) :
    let S := (ContinuousMonoidHom.ofClass F).comp
      (s.comp (ContinuousMonoidHom.ofClass E))
    FiniteSpecializationFactorCriterion (MixedAbelianProSigma.map sigma S) := by
  intro S
  let e := MixedAbelianProSigma.congr sigma E.symm
  let f := MixedAbelianProSigma.congr sigma F
  refine finiteSpecializationFactorCriterion_of_comparisonSquare
    (MixedAbelianProSigma.map sigma s) (MixedAbelianProSigma.map sigma S) e f ?_ h
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma G) z
  change mk sigma (F (s (E (E.symm x)))) = mk sigma (F (s x))
  rw [E.apply_symm_apply]

private theorem projection_conjAut {Y X : Scheme.{u}} (l : Y ⟶ X)
    {Ω : Type u} [Field Ω] (y : Spec (.of Ω) ⟶ Y) (z : Spec (.of Ω) ⟶ X)
    (s : fiber (y ≫ l) ≅ fiber z) (v : π₁ᵉᵗ(y)) :
    autHomOfCompIso (FiniteEtale.pullback l) (pullbackFiberIso l y ≪≫ s) v =
      s.conjAut (fundamentalGroupHom l y v) := by
  change (pullbackFiberIso l y ≪≫ s).conjAut _ = _
  rw [Iso.trans_conjAut]
  rfl

private theorem conjugate_square_path {C : Type*} [Category C] {A B : C}
    (s : A ≅ B) (d : Aut B) (a : Aut A) (b : Aut B)
    (h : b = d * s.conjAut a * d⁻¹) : (s ≪≫ d.asIso).conjAut a = b := by
  rw [Iso.trans_conjAut, h]
  apply Aut.ext
  rw [Iso.conjAut_apply, Aut.mul_asIso, Aut.mul_asIso, Aut.inv_asIso]

private theorem exists_fibreProjectionSquarePath
    {W V Y X : Scheme.{u}} (q : W ⟶ V) (p : V ⟶ X) (j : W ⟶ Y) (l : Y ⟶ X)
    (h : q ≫ p = j ≫ l) {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ W) :
    ∃ t : fiber ((x ≫ j) ≫ l) ≅ fiber ((x ≫ q) ≫ p), ∀ g : π₁ᵉᵗ(x),
      t.conjAut (fundamentalGroupHom l (x ≫ j) (fundamentalGroupHom j x g)) =
        fundamentalGroupHom p (x ≫ q) (fundamentalGroupHom q x g) := by
  have hp : (x ≫ j) ≫ l = (x ≫ q) ≫ p :=
    (Category.assoc x j l).trans
      ((congrArg (x ≫ ·) h.symm).trans (Category.assoc x q p).symm)
  let s := eqToIso (congrArg fiber hp)
  obtain ⟨d, hd⟩ := fundamentalGroupHom_square_inner q l j p h x (x ≫ j) (x ≫ q)
    ((x ≫ q) ≫ p) (pullbackFiberIso q x) (pullbackFiberIso l (x ≫ j) ≪≫ s)
    (pullbackFiberIso j x) (pullbackFiberIso p (x ≫ q))
  refine ⟨s ≪≫ d.asIso, fun g => ?_⟩
  apply conjugate_square_path
  exact (hd g).trans (congrArg (fun z => d * z * d⁻¹)
    (projection_conjAut l (x ≫ j) _ s (fundamentalGroupHom j x g)))

/-- The transported specialization on the original geometric points
retains both its projection triangle and the finite quotient criterion. -/
theorem exists_transportGeometricSpecialization_finiteCriterion
    {T U T' U' Y X : Scheme.{u}}
    (qη : T' ⟶ T) (qs : U' ⟶ U) (jη : T' ⟶ Y) (js : U' ⟶ Y)
    (pη : T ⟶ X) (ps : U ⟶ X) (l : Y ⟶ X)
    (hη : qη ≫ pη = jη ≫ l) (hs : qs ≫ ps = js ≫ l)
    [(FiniteEtale.pullback qη).IsEquivalence] [(FiniteEtale.pullback qs).IsEquivalence]
    {Ωη Ωs : Type u} [Field Ωη] [Field Ωs]
    (xη : Spec (.of Ωη) ⟶ T') (xs : Spec (.of Ωs) ⟶ U')
    (t : fiber (xη ≫ jη) ≅ fiber (xs ≫ js))
    (spHat : π₁ᵉᵗ(xη) →ₜ* π₁ᵉᵗ(xs))
    (hhat : ∀ b, fundamentalGroupHom js xs (spHat b) =
      continuousConjAut t (fundamentalGroupHom jη xη b))
    (sigma : Set ℕ)
    (hfin : FiniteSpecializationFactorCriterion (MixedAbelianProSigma.map sigma spHat))
    (hspHat : Function.Surjective spHat) :
    ∃ (tOld : fiber ((xη ≫ qη) ≫ pη) ≅ fiber ((xs ≫ qs) ≫ ps))
      (sp : π₁ᵉᵗ(xη ≫ qη) →ₜ* π₁ᵉᵗ(xs ≫ qs)),
      (∀ a, fundamentalGroupHom ps (xs ≫ qs) (sp a) =
        continuousConjAut tOld (fundamentalGroupHom pη (xη ≫ qη) a)) ∧
      (∀ a, sp (fundamentalGroupHom qη xη a) = fundamentalGroupHom qs xs (spHat a)) ∧
      Function.Surjective sp ∧
      FiniteSpecializationFactorCriterion (MixedAbelianProSigma.map sigma sp) := by
  let eη := autEquivOfCompIsoOfEquivalence (FiniteEtale.pullback qη) (pullbackFiberIso qη xη)
  let es := autEquivOfCompIsoOfEquivalence (FiniteEtale.pullback qs) (pullbackFiberIso qs xs)
  let sp := (ContinuousMonoidHom.ofClass es).comp
    (spHat.comp (ContinuousMonoidHom.ofClass eη.symm))
  have hηe (a : π₁ᵉᵗ(xη)) : eη a = fundamentalGroupHom qη xη a :=
    autEquivOfCompIsoOfEquivalence_apply _ _ _
  have hse (a : π₁ᵉᵗ(xs)) : es a = fundamentalGroupHom qs xs a :=
    autEquivOfCompIsoOfEquivalence_apply _ _ _
  have hsp (a : π₁ᵉᵗ(xη)) : sp (eη a) = es (spHat a) := by
    change es (spHat (eη.symm (eη a))) = es (spHat a)
    rw [eη.symm_apply_apply]
  obtain ⟨cη, hcη⟩ := exists_fibreProjectionSquarePath qη pη jη l hη xη
  obtain ⟨cs, hcs⟩ := exists_fibreProjectionSquarePath qs ps js l hs xs
  let tl : fiber ((xη ≫ jη) ≫ l) ≅ fiber ((xs ≫ js) ≫ l) :=
    (pullbackFiberIso l (xη ≫ jη)).symm ≪≫
      Functor.isoWhiskerLeft (FiniteEtale.pullback l) t ≪≫ pullbackFiberIso l (xs ≫ js)
  have hrep (a : π₁ᵉᵗ(xη)) :
      sp (fundamentalGroupHom qη xη a) = fundamentalGroupHom qs xs (spHat a) := by
    rw [← hηe, hsp, hse]
  refine ⟨cη.symm ≪≫ tl ≪≫ cs, sp, ?_, hrep,
    es.surjective.comp (hspHat.comp eη.symm.surjective),
    mixed_finiteCriterion_comp_equiv sigma spHat eη.symm es hfin⟩
  intro a
  obtain ⟨b, rfl⟩ := eη.surjective a
  rw [hsp, hse, hηe, ← hcs, ← hcη]
  change _ = (cη.symm ≪≫ tl ≪≫ cs).conjAut
    (cη.conjAut (fundamentalGroupHom l (xη ≫ jη) (fundamentalGroupHom jη xη b)))
  rw [Iso.trans_conjAut, Iso.trans_conjAut]
  rw [show cη.symm.conjAut (cη.conjAut _) = _ from cη.conjAut.symm_apply_apply _]
  apply congrArg cs.conjAut
  exact (congrArg (fundamentalGroupHom l (xs ≫ js)) (hhat b)).trans
    (fundamentalGroupHom_conjAut l (xη ≫ jη) (xs ≫ js) t (fundamentalGroupHom jη xη b)).symm

end AnabelianGeometry.WeightFiltration
