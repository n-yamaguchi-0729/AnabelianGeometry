/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.WeightFiltration.ArithmeticAlignedCoefficientEmbedding

/-! # Coefficient alignment at a separably closed arithmetic point

A separable closure of the base embeds into the chosen separably closed point
field. The embedding realizes the original comparison of geometric points,
so arithmetic source actions have their original Galois labels.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale
open scoped FintypeCatDiscrete

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem separableFieldFiberExtension_point_at_eq
    (k κ Ω : Type u) [Field k] [Field κ] [Field Ω]
    [Algebra k κ] [AκΩ : Algebra κ Ω] [AkΩ : Algebra k Ω]
    [tower : IsScalarTower k κ Ω] [IsSepClosed κ] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Spec (.of k)) (hz : z = ξ k Ω)
    (A : FiniteEtale (Spec (.of k))) (x : (fib k κ).obj A) :
    (fiberObjEquivHom z A
      (((fieldFiberExtensionIso k κ Ω) ≪≫
        (eqToIso (congrArg fiber hz)).symm).hom.app A x)).left =
      ξ κ Ω ≫ (fiberObjEquivHom (ξ k κ) A x).left := by
  subst z
  exact fieldFiberExtensionIso_point k κ Ω A x

private theorem exists_separableFieldEmbedding_realizing_fiberIso
    (k κ Ω : Type u) [Field k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Spec (.of k)) (t : fiber z ≅ fib k κ) :
    let _AkΩ : Algebra k Ω := (Spec.preimage z).hom.toAlgebra
    ∃ j : κ →ₐ[k] Ω,
      let _AκΩ : Algebra κ Ω := j.toRingHom.toAlgebra
      let _hkκΩ : IsScalarTower k κ Ω :=
        IsScalarTower.of_algebraMap_eq (fun a => (j.commutes a).symm)
      let hz : z = ξ k Ω := (Spec.map_preimage z).symm
      fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hz)).symm = t.symm := by
  intro AkΩ
  let j₀ : κ →ₐ[k] Ω := IsSepClosed.lift
  let AκΩ₀ : Algebra κ Ω := j₀.toRingHom.toAlgebra
  let hkκΩ₀ : IsScalarTower k κ Ω :=
    IsScalarTower.of_algebraMap_eq (fun a => (j₀.commutes a).symm)
  let hz : z = ξ k Ω := (Spec.map_preimage z).symm
  let S := fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hz)).symm
  let δ : Aut (fib k κ) := Aut.of (t.symm ≪≫ S.symm)
  let ε := suppliedGaloisEquivFundamentalGroup k κ
  let σ := ε.symm δ
  have hσ : ε σ = δ := ε.apply_symm_apply δ
  have hfactor : (ε σ).asIso ≪≫ S = t.symm := by
    rw [hσ]
    apply Iso.ext
    change (t.inv ≫ S.inv) ≫ S.hom = t.inv
    rw [Category.assoc, S.inv_hom_id, Category.comp_id]
  let j : κ →ₐ[k] Ω := j₀.comp σ.toAlgHom
  refine ⟨j, ?_⟩
  intro AκΩ hkκΩ hz'
  apply Iso.ext
  apply NatTrans.ext
  funext A
  apply FintypeCat.hom_ext
  intro x
  apply (fiberObjEquivHom z A).injective
  apply Over.OverMorphism.ext
  have hnew := separableFieldFiberExtension_point_at_eq k κ Ω z hz' A x
  have hold := separableFieldFiberExtension_point_at_eq k κ Ω
    (AκΩ := AκΩ₀) (AkΩ := AkΩ) (tower := hkκΩ₀) z hz A ((ε σ).asIso.hom.app A x)
  have hact := AlgebraicGeometry.FiniteEtale.suppliedGaloisEquivFundamentalGroup_point k κ σ A x
  have hval : S.hom.app A ((ε σ).asIso.hom.app A x) = t.inv.app A x :=
    congrArg (fun e : fib k κ ≅ fiber z => e.hom.app A x) hfactor
  calc
    (fiberObjEquivHom z A
      (((fieldFiberExtensionIso k κ Ω) ≪≫
        (eqToIso (congrArg fiber hz')).symm).hom.app A x)).left =
        Spec.map (CommRingCat.ofHom j.toRingHom) ≫
          (fiberObjEquivHom (ξ k κ) A x).left := hnew
    _ = Spec.map (CommRingCat.ofHom j₀.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
          (fiberObjEquivHom (ξ k κ) A x).left) := by
      change Spec.map (CommRingCat.ofHom (j₀.toRingHom.comp σ.toRingHom)) ≫ _ = _
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    _ = Spec.map (CommRingCat.ofHom j₀.toRingHom) ≫
        (fiberObjEquivHom (ξ k κ) A ((ε σ).asIso.hom.app A x)).left :=
      congrArg (fun q => Spec.map (CommRingCat.ofHom j₀.toRingHom) ≫ q) hact.symm
    _ = (fiberObjEquivHom z A (S.hom.app A ((ε σ).asIso.hom.app A x))).left := hold.symm
    _ = (fiberObjEquivHom z A (t.inv.app A x)).left :=
      congrArg (fun y => (fiberObjEquivHom z A y).left) hval

/-- A separably closed point field admits a coefficient embedding realizing the
original arithmetic comparison and preserving every source-action label. -/
theorem exists_arithmeticAlignedCoefficientEmbedding_of_isSepClosed
    (k κ Ω : Type u) [Field k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    [IsSepClosed Ω]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (xi : Spec (.of Ω) ⟶ X) :
    let _AkΩ : Algebra k Ω := (Spec.preimage (xi ≫ f)).hom.toAlgebra
    ∃ j : κ →ₐ[k] Ω,
      let _AκΩ : Algebra κ Ω := j.toRingHom.toAlgebra
      let _hkκΩ : IsScalarTower k κ Ω :=
        IsScalarTower.of_algebraMap_eq (fun a => (j.commutes a).symm)
      let hbase : xi ≫ f = ξ k Ω := (Spec.map_preimage (xi ≫ f)).symm
      let t := (nonempty_fiber_iso (xi ≫ f) (ξ k κ)).some
      (fieldFiberExtensionIso k κ Ω ≪≫
        (eqToIso (congrArg fiber hbase)).symm = t.symm) ∧
      ∀ (e : Spec (.of Ω) ≅ Spec (.of Ω)) (ρ : Ω →+* Ω)
        (_he : e.hom = Spec.map (CommRingCat.ofHom ρ)) (σ : Gal(κ/k))
        (_hρ : ρ.comp (algebraMap κ Ω) = (algebraMap κ Ω).comp σ.toRingHom)
        (hsource : e.hom ≫ xi = xi),
        arithmeticFundamentalGroupHom k κ f xi
          (Aut.of (fiberSourceIso xi e ≪≫ eqToIso (congrArg fiber hsource))) = σ := by
  intro AkΩ
  let t := (nonempty_fiber_iso (xi ≫ f) (ξ k κ)).some
  obtain ⟨j, hj⟩ := exists_separableFieldEmbedding_realizing_fiberIso k κ Ω (xi ≫ f) t
  refine ⟨j, ?_⟩
  intro AκΩ hkκΩ hbase _t
  have hreal : fieldFiberExtensionIso k κ Ω ≪≫
      (eqToIso (congrArg fiber hbase)).symm = t.symm := hj
  refine ⟨hreal, ?_⟩
  intro e ρ he σ hρ hsource
  exact arithmeticFundamentalGroupHom_sourceAction_of_alignedComparison
    k κ Ω f xi hbase hreal e ρ he σ hρ hsource

end AnabelianGeometry.WeightFiltration
