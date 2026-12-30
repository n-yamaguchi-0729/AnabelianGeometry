module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteGenericGaloisPointedSquare
public import Nyll.AnabelianGeometry.WeightFiltration.SharedKummerArithmeticLabel

/-! # The original cover lift in the shared rational root chart -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open EtaleFundamentalGroups.Inertia
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

/-- The root-chart comparison identifies the original cover point with the
literal rational configuration point of the same ambient field. -/
theorem rationalConfiguration_sharedCoverChart_point
    (k κ : Type) [Field k] [CharZero k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    {X : Scheme} [IsIntegral X] (J : X ≅ (rationalConfigurationOpen s : Scheme))
    (C : RatFunc k ≃+* X.functionField)
    (Ω : Type) [Field Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    [Algebra X.functionField Ω]
    (x : Spec (.of Ω) ⟶ X) (hx : x = X.genericExtensionMorphism Ω)
    (hC : (J.hom.denseFieldMap J.hom.homeomorph.surjective.denseRange).comp
      (rationalConfigurationArithmeticFunctionFieldEquiv k s).toRingHom = C.toRingHom)
    (hΩ : (algebraMap X.functionField Ω).comp C.toRingHom =
      (algebraMap (RatFunc κ) Ω).comp (algebraMap (RatFunc k) (RatFunc κ))) :
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ s Ω
    x ≫ J.hom = rationalConfigurationArithmeticBasePoint k κ s Ω := by
  intro shared
  let Y := (rationalConfigurationOpen s : Scheme)
  let : Algebra Y.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
  let : IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω :=
    rationalConfigurationSharedAmbient_isAlgClosure k κ s Ω
  let E := rationalConfigurationArithmeticFunctionFieldEquiv k s
  let hj := J.hom.homeomorph.surjective.denseRange
  have hmap : (algebraMap X.functionField Ω).comp (J.hom.denseFieldMap hj) =
      algebraMap Y.functionField Ω := by
    apply RingHom.ext
    intro z
    obtain ⟨t, rfl⟩ := E.surjective z
    have hc := DFunLike.congr_fun hC t
    have ho := DFunLike.congr_fun hΩ t
    change algebraMap X.functionField Ω (J.hom.denseFieldMap hj (E t)) =
      rationalConfigurationGeometricAmbientMap k κ s Ω
        (algebraMap (RatFunc k) (RatFunc κ) (E.symm (E t)))
    rw [E.symm_apply_apply, rationalConfigurationSharedAmbient_map k κ s Ω]
    exact (congrArg (algebraMap X.functionField Ω) hc).trans ho
  have hp : x ≫ J.hom = Y.genericExtensionMorphism Ω :=
    (congrArg (fun z => z ≫ J.hom) hx).trans
      (genericExtensionMorphism_comp_of_ambientMap J.hom hj Ω hmap)
  exact hp.trans (rationalConfigurationOriginalField_suppliers k κ s Ω).2.2.2.2.2.1.symm

end AnabelianGeometry.WeightFiltration
