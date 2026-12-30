/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.FixedLabelKummerCuspCoordinates

/-! # One original arithmetic Kummer label over a common coefficient point -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open scoped FintypeCatDiscrete RatFunc

namespace AnabelianGeometry.WeightFiltration

section SharedPoint

universe u

variable (k κ Ω : Type u) [Field k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [Algebra κ Ω] [Algebra k Ω]
  [IsScalarTower k κ Ω] [IsSepClosed Ω]

/-- The fixed correction determined by the original chosen fiber comparison
at the common coefficient point. -/
def sharedKummerArithmeticLabel : Gal(κ/k) :=
  let : IsSepClosed κ := IsSepClosure.sep_closed k
  let E := fieldFiberExtensionIso k κ Ω
  let t : fib k Ω ≅ fib k κ := (nonempty_fiber_iso (ξ k Ω) (ξ k κ)).some
  (suppliedGaloisEquivFundamentalGroup k κ).symm (Aut.of (E ≪≫ t))

omit [IsSepClosure k κ] [Algebra κ Ω] [IsScalarTower k κ Ω] in
private theorem chosenBaseFiberIso_eq_of_point_eq [IsSepClosed κ]
    (x : Spec (.of Ω) ⟶ Spec (.of k)) (hx : x = ξ k Ω) :
    (eqToIso (congrArg fiber hx)).symm ≪≫ (nonempty_fiber_iso x (ξ k κ)).some =
      (nonempty_fiber_iso (ξ k Ω) (ξ k κ)).some := by
  subst x
  exact Iso.refl_trans _

/-- The shared label belongs to each actual original arithmetic projection
whose geometric point lies over the same coefficient point. -/
theorem arithmeticFundamentalGroupHom_sharedKummerLabel_sourceAction
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : Spec (.of Ω) ⟶ X)
    (hbase : x ≫ f = ξ k Ω)
    (e : Spec (.of Ω) ≅ Spec (.of Ω)) (ρ : Ω →+* Ω)
    (he : e.hom = Spec.map (CommRingCat.ofHom ρ)) (σ : Gal(κ/k))
    (hρ : ρ.comp (algebraMap κ Ω) = (algebraMap κ Ω).comp σ.toRingHom)
    (hsource : e.hom ≫ x = x) :
    arithmeticFundamentalGroupHom k κ f x
        (Aut.of (fiberSourceIso x e ≪≫ eqToIso (congrArg fiber hsource))) =
      sharedKummerArithmeticLabel k κ Ω * σ * (sharedKummerArithmeticLabel k κ Ω)⁻¹ := by
  let : IsSepClosed κ := IsSepClosure.sep_closed k
  let ε := suppliedGaloisEquivFundamentalGroup k κ
  let E := fieldFiberExtensionIso k κ Ω
  let q := eqToIso (congrArg fiber hbase)
  let tc := q ≪≫ E.symm
  let t : fiber (x ≫ f) ≅ fib k κ := (nonempty_fiber_iso (x ≫ f) (ξ k κ)).some
  let g : Aut (fiber x) := Aut.of (fiberSourceIso x e ≪≫ eqToIso (congrArg fiber hsource))
  let δ : Aut (fib k κ) := Aut.of (tc.symm ≪≫ t)
  have hfield := fundamentalGroupHom_sourceAction_eq_extendedGalois
    k κ Ω f x e ρ he σ hρ hsource hbase
  have hc : tc.conjAut (fundamentalGroupHom f x g) = ε σ := by
    change (q ≪≫ E.symm).conjAut (fundamentalGroupHom f x g) = ε σ
    rw [Iso.trans_conjAut, hfield]
    change E.symm.conjAut (E.conjAut (ε σ)) = ε σ
    apply Aut.ext
    simp only [Iso.conjAut_apply, Iso.symm_symm_eq, Iso.trans_assoc,
      Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]
  have hδ : ε.symm δ = sharedKummerArithmeticLabel k κ Ω := by
    change ε.symm (Aut.of ((q ≪≫ E.symm).symm ≪≫ t)) =
      ε.symm (Aut.of (E ≪≫ (nonempty_fiber_iso (ξ k Ω) (ξ k κ)).some))
    rw [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
    exact congrArg (fun d => ε.symm (Aut.of (E ≪≫ d)))
      (chosenBaseFiberIso_eq_of_point_eq k κ Ω (x ≫ f) hbase)
  have hchoice := continuousConjAut_eq_conj tc t (fundamentalGroupHom f x g)
  change t.conjAut (fundamentalGroupHom f x g) =
    δ * tc.conjAut (fundamentalGroupHom f x g) * δ⁻¹ at hchoice
  rw [hc] at hchoice
  change ε.symm (t.conjAut (fundamentalGroupHom f x g)) = _
  rw [hchoice, map_mul, map_mul, map_inv, ε.symm_apply_apply, hδ]

end SharedPoint

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

/-- Each normalized rational chart with the original arithmetic point can use
the shared label of its literal coefficient embeddings. -/
theorem rationalConfigurationKummerLabel_shared
    (k κ : Type) [Field k] [CharZero k] [Field κ] [Algebra k κ]
    [IsAlgClosed κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω] :
    let : Algebra k Ω := rationalConfigurationBaseAmbientAlgebra k κ s Ω
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    let : IsScalarTower k κ Ω :=
      (rationalConfigurationAmbient_scalarTowers k κ s Ω).2.2.2.2.1
    RationalConfigurationKummerLabel k κ s Ω (sharedKummerArithmeticLabel k κ Ω) := by
  intro baseAlgebra coefficientAlgebra tower
  let X := (rationalConfigurationOpen s : Scheme)
  let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
  let xi := rationalConfigurationArithmeticBasePoint k κ s Ω
  let f := (rationalConfigurationOpen s).ι ≫ π k 1
  have hsup := rationalConfigurationOriginalField_suppliers k κ s Ω
  have hpoint : xi = X.genericExtensionMorphism Ω := hsup.2.2.2.2.2.1
  have hbase : xi ≫ f = ξ k Ω :=
    (congrArg (fun y : Spec (.of Ω) ⟶ X => y ≫ f) hpoint).trans hsup.2.2.2.2.2.2.1
  exact arithmeticFundamentalGroupHom_sharedKummerLabel_sourceAction k κ Ω f xi hbase

/-- Use one closure of the common rational coordinate field for all the
actual original function fields, retaining their given chart equivalences. -/
@[instance_reducible]
def rationalConfigurationSharedAmbientAlgebra
    (k κ : Type) [Field k] [Field κ] [Algebra k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [Algebra (RatFunc κ) Ω] :
    Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
  ((algebraMap (RatFunc κ) Ω).comp
    (rationalConfigurationGeometricFunctionFieldEquiv k κ s).symm.toRingHom).toAlgebra

/-- The chart-induced ambient map is exactly the original shared rational
coordinate algebra map, independently of the finite configuration. -/
theorem rationalConfigurationSharedAmbient_map
    (k κ : Type) [Field k] [Field κ] [Algebra k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [Algebra (RatFunc κ) Ω] :
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ s Ω
    rationalConfigurationGeometricAmbientMap k κ s Ω = algebraMap (RatFunc κ) Ω := by
  intro ambient
  ext z
  change algebraMap (RatFunc κ) Ω ((rationalConfigurationGeometricFunctionFieldEquiv k κ s).symm
    ((rationalConfigurationGeometricFunctionFieldEquiv k κ s) z)) = _
  rw [RingEquiv.symm_apply_apply]

/-- The same ambient field is an algebraic closure of the function field of
each original normalized open chart. -/
theorem rationalConfigurationSharedAmbient_isAlgClosure
    (k κ : Type) [Field k] [Field κ] [Algebra k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω] :
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ s Ω
    IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω := by
  intro ambient
  let U := originalFieldGeometricScheme k κ s
  let : Algebra (RatFunc κ) U.functionField := rationalConfigurationGeometricFieldAlgebra k κ s
  let : IsScalarTower (RatFunc κ) U.functionField Ω :=
    IsScalarTower.of_algebraMap_eq' (rationalConfigurationSharedAmbient_map k κ s Ω).symm
  exact ⟨IsAlgClosure.isAlgClosed (RatFunc κ),
    Algebra.IsAlgebraic.tower_top (K := RatFunc κ) U.functionField⟩

private theorem sharedKummerArithmeticLabel_congr
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω] [Algebra k κ] [IsSepClosure k κ]
    [IsSepClosed Ω] (a a' : Algebra k Ω) (b b' : Algebra κ Ω)
    (t : let := a; let := b; IsScalarTower k κ Ω)
    (t' : let := a'; let := b'; IsScalarTower k κ Ω)
    (ha : a = a') (hb : b = b') :
    (let := a; let := b; let := t; sharedKummerArithmeticLabel k κ Ω) =
      (let := a'; let := b'; let := t'; sharedKummerArithmeticLabel k κ Ω) := by
  subst a'
  subst b'
  rfl

/-- The same literal ambient coefficient map gives one correction for both
original arithmetic markings. This does not change either original point. -/
theorem exists_rationalConfigurationKummerLabel_of_ambientMap_eq
    (k κ : Type) [Field k] [CharZero k] [Field κ] [Algebra k κ]
    [IsAlgClosed κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω]
    (h : rationalConfigurationGeometricAmbientMap k κ s Ω =
      rationalConfigurationGeometricAmbientMap k κ t Ω) :
    ∃ α : Gal(κ/k), RationalConfigurationKummerLabel k κ s Ω α ∧
      RationalConfigurationKummerLabel k κ t Ω α := by
  let a := rationalConfigurationBaseAmbientAlgebra k κ s Ω
  let a' := rationalConfigurationBaseAmbientAlgebra k κ t Ω
  let b := rationalConfigurationConstantAmbientAlgebra k κ s Ω
  let b' := rationalConfigurationConstantAmbientAlgebra k κ t Ω
  have ha : a = a' := congrArg (fun f : RatFunc κ →+* Ω =>
    ((f.comp (algebraMap κ (RatFunc κ))).comp (algebraMap k κ)).toAlgebra) h
  have hb : b = b' := congrArg (fun f : RatFunc κ →+* Ω =>
    (f.comp (algebraMap κ (RatFunc κ))).toAlgebra) h
  let tower₁ := (rationalConfigurationAmbient_scalarTowers k κ s Ω).2.2.2.2.1
  let tower₂ := (rationalConfigurationAmbient_scalarTowers k κ t Ω).2.2.2.2.1
  have hα := sharedKummerArithmeticLabel_congr k κ Ω a a' b b' tower₁ tower₂ ha hb
  exact ⟨_, rationalConfigurationKummerLabel_shared k κ s Ω,
    hα.symm ▸ rationalConfigurationKummerLabel_shared k κ t Ω⟩

/-- One closure of the normalized rational coordinate field supplies a common
Kummer label for the two actual arithmetic projections. -/
theorem exists_rationalConfigurationKummerLabel_of_sharedAmbient
    (k κ : Type) [Field k] [CharZero k] [Field κ] [Algebra k κ]
    [IsAlgClosed κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω] :
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ s Ω
    let : Algebra (originalFieldGeometricScheme k κ t).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ t Ω
    let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc κ)
    ∃ α : Gal(κ/k), RationalConfigurationKummerLabel k κ s Ω α ∧
      RationalConfigurationKummerLabel k κ t Ω α := by
  intro ambient₁ ambient₂ closedΩ
  let := rationalConfigurationSharedAmbient_isAlgClosure k κ s Ω
  let := rationalConfigurationSharedAmbient_isAlgClosure k κ t Ω
  exact exists_rationalConfigurationKummerLabel_of_ambientMap_eq k κ s t Ω
    ((rationalConfigurationSharedAmbient_map k κ s Ω).trans
      (rationalConfigurationSharedAmbient_map k κ t Ω).symm)

end AnabelianGeometry.WeightFiltration
