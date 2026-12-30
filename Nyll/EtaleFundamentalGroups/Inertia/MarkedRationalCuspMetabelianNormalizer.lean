/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.RationalFirstCoverArithmeticImage
public import Nyll.EtaleFundamentalGroups.Inertia.RationalCuspMetabelianNormalizer

/-! # Full metabelian invariance of the inertia at a marked rational point -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale SchemeTheory NeronModelInfra
open ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Inertia

attribute [local instance] normalizationCommAlgGaloisAction
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion
    AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

/-- At a rational point of the normal compactification the literal stalk
normalization prime provides the full geometric metabelian inertia
subgroup at the original generic base point. Every original Galois
label has a representative normalizing this same subgroup. -/
theorem markedRationalCusp_metabelian_normalizer_full_image
    (k K Ω : Type) [Field k] [Field K] [Field Ω]
    [Algebra k K] [IsSepClosure k K] [IsAlgClosure k K] [IsAlgClosed K]
    {C U : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsIntegral U] [IsNormalIntegral U]
    (c : C ⟶ Spec (.of k)) (j : U ⟶ C) [IsOpenImmersion j]
    (P : Spec (.of k) ⟶ C) (hP : P ≫ c = 𝟙 _)
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω] :
    let v := P (IsLocalRing.closedPoint k)
    let A := C.presheaf.stalk v
    let g := U.fromSpecStalk (genericPoint U)
    let : Algebra A U.functionField := genericFieldSourceStalkAlgebra (g ≫ j) v
    let : IsFractionRing A U.functionField := genericFieldSourceStalk_isFractionRing (g ≫ j) v
    let : Algebra A Ω := ((algebraMap U.functionField Ω).comp
      (algebraMap A U.functionField)).toAlgebra
    let : IsScalarTower A U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal],
    let x := U.genericExtensionMorphism Ω
    let π := arithmeticFundamentalGroupHom k K (j ≫ c) x
    let πₘ := arithmeticMetabelianProjection π
    let m := arithmeticMetabelianMk π.toMonoidHom.ker
    let q := (fieldSourceAbsoluteGaloisHom U.functionField Ω g).toMonoidHom
    let I := ((Q.inertia Gal(Ω/U.functionField)).map q).map m.toMonoidHom
    let J := I.comap πₘ.toMonoidHom.ker.subtype
    J.map πₘ.toMonoidHom.ker.subtype = I ∧ ∀ σ : Gal(K/k),
      ∃ a : ArithmeticMetabelianQuotient π.toMonoidHom.ker,
        πₘ a = σ ∧ J.map (MulAut.conjNormal a).toMonoidHom = J := by
  intro v A g hAF hFrac hAΩ hTower Q hQ x π πₘ m q I J
  let F := U.functionField
  let : Algebra k F := stalkAlgebra (j ≫ c) (genericPoint U)
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  let : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let e : K →ₐ[k] Ω := IsSepClosed.lift (K := k) (L := K) (M := Ω)
  let : Algebra K Ω := e.toRingHom.toAlgebra
  let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
  have hgbase : (g ≫ j) ≫ c = ξ k F := by
    rw [Category.assoc]
    exact fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra (j ≫ c) (genericPoint U)
  let : Algebra k A := stalkAlgebra c v
  let : IsIntegrallyClosed A := IsNormalIntegral.stalk_isIntegrallyClosed v
  let : IsScalarTower k A F := genericFieldSourceStalk_isScalarTower (g ≫ j) v c hgbase
  let : IsScalarTower k A Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    rw [IsScalarTower.algebraMap_eq k F Ω, IsScalarTower.algebraMap_eq k A F,
      ← RingHom.comp_assoc]
    rfl
  let r : A →ₐ[k] k := Scheme.rationalPointStalkAlgHom c P hP
  have hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal A :=
    Scheme.rationalPointStalkAlgHom_ker c P hP
  have hx : (ξ F Ω ≫ g) ≫ (j ≫ c) = ξ k Ω := by
    rw [Category.assoc, ← Category.assoc g j c, hgbase, fieldGeometricPoint_comp k F Ω]
  exact rationalCusp_metabelian_normalizer_full_image k A F K Ω Q r hr (j ≫ c) g hx

end EtaleFundamentalGroups.Inertia
