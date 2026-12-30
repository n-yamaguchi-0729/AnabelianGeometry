module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.GeometricConstantCoverComparison
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceClosure

/-!
# The same original geometric point from two finite models

Its two literal pullback projections determine the geometric point and its
ambient algebra. The iterated points then agree through the tower isomorphism.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.SmoothProperCurve

namespace AnabelianGeometry.WeightFiltration

/-- A literal generic-extension point determines the algebra of the ambient
field over the actual original function field. -/
theorem genericExtensionMorphism_ambientAlgebra_eq
    (X : Scheme) [IsIntegral X] (Ω : Type) [Field Ω]
    (A B : Algebra X.functionField Ω)
    (h : (let _A : Algebra X.functionField Ω := A; X.genericExtensionMorphism Ω) =
      (let _B : Algebra X.functionField Ω := B; X.genericExtensionMorphism Ω)) : A = B := by
  let a := @algebraMap X.functionField Ω _ _ A
  let b := @algebraMap X.functionField Ω _ _ B
  let i := X.fromSpecStalk (genericPoint X)
  have hpoints : Spec.map (CommRingCat.ofHom a) ≫ i =
      Spec.map (CommRingCat.ofHom b) ≫ i := h
  have hab : CommRingCat.ofHom a = CommRingCat.ofHom b :=
    Spec.map_injective ((cancel_mono i).mp hpoints)
  exact Algebra.algebra_ext A B (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hab))

/-- The original coefficient point and the original arithmetic point
determine the geometric lift and the ambient function-field algebra. -/
theorem genericExtensionMorphism_ambientAlgebra_eq_of_pullback_projections
    {S T X : Scheme} (a : T ⟶ S) (f : X ⟶ S) [IsIntegral (pullback a f)]
    (Ω : Type) [Field Ω] (A B : Algebra (pullback a f : Scheme).functionField Ω) :
    let U := (pullback a f : Scheme)
    let x := let _A : Algebra U.functionField Ω := A; U.genericExtensionMorphism Ω
    let y := let _B : Algebra U.functionField Ω := B; U.genericExtensionMorphism Ω
    ∀ (z : Spec (.of Ω) ⟶ T) (xi : Spec (.of Ω) ⟶ X),
      x ≫ pullback.fst a f = z → y ≫ pullback.fst a f = z →
      x ≫ pullback.snd a f = xi → y ≫ pullback.snd a f = xi → x = y ∧ A = B := by
  intro U x y z xi hxz hyz hxξ hyξ
  have h : x = y := pullback.hom_ext (hxz.trans hyz.symm) (hxξ.trans hyξ.symm)
  exact ⟨h, genericExtensionMorphism_ambientAlgebra_eq U Ω A B h⟩

/-- The two original iterated points match under the comparison over the
direct geometric base change, whenever their actual original projections agree. -/
theorem geometricConstantCoverPoints_eq_of_original_projections
    (k E L κ : Type) [Field k] [Field E] [Field L] [Field κ]
    [Algebra k E] [Algebra k L] [Algebra k κ] [Algebra E κ] [Algebra L κ]
    [IsScalarTower k E κ] [IsScalarTower k L κ]
    {X : Scheme} (f : X ⟶ Spec (.of k)) {Ω : Type} [Field Ω] :
    let T := geometricConstantCoverIso k E κ f
    let R := geometricConstantCoverIso k L κ f
    ∀ (y : Spec (.of Ω) ⟶ pullback (specMap E κ) (pullback.fst (specMap k E) f))
      (v : Spec (.of Ω) ⟶ pullback (specMap L κ) (pullback.fst (specMap k L) f))
      (z : Spec (.of Ω) ⟶ Spec (.of κ)) (xi : Spec (.of Ω) ⟶ X),
      (y ≫ T.hom) ≫ pullback.fst (specMap k κ) f = z →
      (v ≫ R.hom) ≫ pullback.fst (specMap k κ) f = z →
      (y ≫ T.hom) ≫ pullback.snd (specMap k κ) f = xi →
      (v ≫ R.hom) ≫ pullback.snd (specMap k κ) f = xi →
      y ≫ T.hom = v ≫ R.hom ∧ y ≫ (T ≪≫ R.symm).hom = v := by
  intro T R y v z xi hyz hvz hyξ hvξ
  have h : y ≫ T.hom = v ≫ R.hom :=
    pullback.hom_ext (hyz.trans hvz.symm) (hyξ.trans hvξ.symm)
  refine ⟨h, ?_⟩
  change y ≫ T.hom ≫ R.inv = v
  exact (Category.assoc y T.hom R.inv).symm.trans
    ((congrArg (· ≫ R.inv) h).trans
      ((Category.assoc v R.hom R.inv).trans
        ((congrArg (v ≫ ·) R.hom_inv_id).trans (Category.comp_id v))))

end AnabelianGeometry.WeightFiltration
