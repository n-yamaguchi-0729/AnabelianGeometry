module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.AlignedConstantCoverKummerLabel
public import Nyll.AnabelianGeometry.KummerTheory.CyclicRootAmbientField
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.OriginalPeripheralPrimaryParameter

/-! # The cyclotomic correction at the original aligned points -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The arithmetic marking label of the actual point of a configuration. -/
def rationalConfigurationChosenKummerLabel
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ]
    [Algebra k κ] [IsAlgClosed κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω] : Gal(κ/k) :=
  let : Algebra k Ω := rationalConfigurationBaseAmbientAlgebra k κ s Ω
  let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
  let : IsScalarTower k κ Ω := (rationalConfigurationAmbient_scalarTowers k κ s Ω).2.2.2.2.1
  sharedKummerArithmeticLabel k κ Ω

private theorem label_eq_of_coefficientAlgebras_eq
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

/-- The two actual normalized points in a common cyclic root field have
one chosen arithmetic label because their literal coordinate maps agree. -/
theorem rationalConfigurationChosenKummerLabel_cyclicBase_eq
    (k κ Ω : Type) [Field k] [CharZero k] [Field κ] [CharZero κ]
    [Field Ω] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (s t : Finset (Projectivization k (k × k))) (m : ℕ) (hm : 0 < m) :
    let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc κ)
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      AnabelianGeometry.KummerTheory.rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s m hm
    let : Algebra (originalFieldGeometricScheme k κ t).functionField Ω :=
      AnabelianGeometry.KummerTheory.rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω t m hm
    rationalConfigurationChosenKummerLabel k κ s Ω =
      rationalConfigurationChosenKummerLabel k κ t Ω := by
  intro clO sO tO
  have h := (AnabelianGeometry.KummerTheory.rationalConfigurationCyclicBaseAmbient_map
    k κ Ω s m hm).trans
    (AnabelianGeometry.KummerTheory.rationalConfigurationCyclicBaseAmbient_map k κ Ω t m hm).symm
  let a := rationalConfigurationBaseAmbientAlgebra k κ s Ω
  let b := rationalConfigurationConstantAmbientAlgebra k κ s Ω
  let a' := rationalConfigurationBaseAmbientAlgebra k κ t Ω
  let b' := rationalConfigurationConstantAmbientAlgebra k κ t Ω
  have ha : a = a' := congrArg (fun f : RatFunc κ →+* Ω =>
    ((f.comp (algebraMap κ (RatFunc κ))).comp (algebraMap k κ)).toAlgebra) h
  have hb : b = b' := congrArg (fun f : RatFunc κ →+* Ω =>
    (f.comp (algebraMap κ (RatFunc κ))).toAlgebra) h
  exact label_eq_of_coefficientAlgebras_eq k κ Ω a a' b b'
    (rationalConfigurationAmbient_scalarTowers k κ s Ω).2.2.2.2.1
    (rationalConfigurationAmbient_scalarTowers k κ t Ω).2.2.2.2.1 ha hb

/-- The normalized chart gives the same cyclotomic marking as the native
constant-cover correction at the original aligned point. -/
theorem aligned_constantCover_cyclotomic_eq_chosenKummerLabel
    (k E κ Ω : Type) [Field k] [Field E] [Field κ] [Field Ω] [CharZero k]
    [CharZero E] [CharZero κ] [IsAlgClosed κ] [IsAlgClosed Ω]
    [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
    [IsAlgClosure E κ] [IsSepClosure k κ] [IsSepClosure E κ] [Field.FG E]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    [Ak : Algebra k Ω] [Aκ : Algebra κ Ω] [tk : IsScalarTower k κ Ω]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]
    (x : Spec (.of Ω) ⟶ X) (hx : x ≫ f = ξ k Ω)
    (ha : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hx)).symm =
      ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm)
    (s : Finset (Projectivization E (E × E)))
    [Algebra (originalFieldGeometricScheme E κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme E κ s).functionField Ω]
    (hv : (originalFieldGeometricScheme E κ s).genericExtensionMorphism Ω ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
        ((rationalConfigurationOpen s).ι ≫ π E 1) = ξ κ Ω)
    (ell : ℕ) [Fact ell.Prime] :
    cyclotomicCharacter κ ell (arithmeticConstantFieldComparisonOverE k E κ f x).toRingEquiv =
      cyclotomicCharacter κ ell (rationalConfigurationChosenKummerLabel E κ s Ω).toRingEquiv := by
  let AE := rationalConfigurationBaseAmbientAlgebra E κ s Ω
  let Aκ' := rationalConfigurationConstantAmbientAlgebra E κ s Ω
  let tE' := (rationalConfigurationAmbient_scalarTowers E κ s Ω).2.2.2.2.1
  have hAκ : Aκ' = Aκ :=
    rationalConfigurationConstantAmbientAlgebra_eq_of_point E κ Ω (Aκ := Aκ) s hv
  have tE : (let := AE; let := Aκ; IsScalarTower E κ Ω) := by
    exact hAκ ▸ tE'
  let : Algebra E Ω := AE
  let : Algebra κ Ω := Aκ
  let : IsScalarTower E κ Ω := tE
  let : IsScalarTower k E Ω :=
    IsScalarTower.of_algebraMap_eq (fun z => by
      calc
        algebraMap k Ω z = algebraMap κ Ω (algebraMap k κ z) :=
          IsScalarTower.algebraMap_apply k κ Ω z
        _ = algebraMap E Ω (algebraMap k E z) := by
          rw [IsScalarTower.algebraMap_apply k E κ, ← IsScalarTower.algebraMap_apply E κ Ω])
  have h := aligned_constantCover_cyclotomic_eq_sharedKummerLabel k E κ Ω f x hx ha ell
  have hLabel := label_eq_of_coefficientAlgebras_eq E κ Ω AE AE Aκ Aκ'
    (inferInstance : IsScalarTower E κ Ω) tE' rfl hAκ.symm
  exact h.trans (congrArg (fun g : Gal(κ/E) => cyclotomicCharacter κ ell g.toRingEquiv) hLabel)

end AnabelianGeometry.WeightFiltration
