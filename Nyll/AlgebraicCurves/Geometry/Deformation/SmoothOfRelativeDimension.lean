/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.SmoothDimensionCharts
import Nyll.SchemeTheory.RingTheory.Smooth.AlgebraFormallyEtaleFormallySmooth

/-! # Reading the global smooth dimension at a rational point -/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Deformation.Proofs
namespace smoothOfRelativeDimension_of_finrank_cotangentSpace_eq

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct

universe u

namespace P2mRelDim

/-- At a rational point the conormal sequence identifies the cotangent
space with the fibre of the module of differentials. -/
private noncomputable def rationalFibre {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing S] [Algebra R S] [Algebra.FormallySmooth R S]
    (h : Function.Bijective (algebraMap R (IsLocalRing.ResidueField S))) :
    IsLocalRing.CotangentSpace S ≃ₗ[IsLocalRing.ResidueField S]
      IsLocalRing.ResidueField S ⊗[S] Ω[S⁄R] := by
  let F := IsLocalRing.ResidueField S
  have quotient : Function.Surjective (algebraMap S F) := Ideal.Quotient.mk_surjective
  have smooth : Algebra.FormallySmooth R F :=
    Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective (Algebra.ofId R F) h)
  have iso : Function.Bijective (KaehlerDifferential.kerCotangentToTensor R S F) := by
    refine ⟨(Algebra.FormallySmooth.kerCotangentToTensor_injective_iff
      (R := R) (P := S) (A := F) quotient).mpr inferInstance, ?_⟩
    have : Subsingleton Ω[F⁄R] := KaehlerDifferential.subsingleton_of_surjective R F h.2
    intro v
    exact (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange R S F quotient v).mp
      (Subsingleton.elim _ _)
  have ideal : IsLocalRing.maximalIdeal S = RingHom.ker (algebraMap S F) := by
    rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ker_residue]
  let identify := Ideal.Cotangent.equivOfEq _ _ ideal
  exact (identify.trans (LinearEquiv.ofBijective _ iso)).extendScalarsOfSurjective quotient

theorem finrank_cotangentSpace_eq_of_isLocalization
    {R A S : Type u} [CommRing R] [CommRing A] [CommRing S] [IsLocalRing S]
    [Algebra R A] [Algebra A S] [Algebra R S] [IsScalarTower R A S]
    (M : Submonoid A) [IsLocalization M S] [Nontrivial A]
    (m : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension m R A]
    (hres : Function.Bijective (algebraMap R (IsLocalRing.ResidueField S))) :
    Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.CotangentSpace S) = m := by
  have : Algebra.IsStandardSmooth R A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth m
  have : Algebra.FormallyEtale A S := Algebra.FormallyEtale.of_isLocalization M
  have : Algebra.FormallySmooth A S := Algebra.FormallySmooth.of_isLocalization M
  have : Algebra.FormallySmooth R A := Algebra.Smooth.formallySmooth
  have : Algebra.FormallySmooth R S := Algebra.FormallySmooth.comp R A S
  let changeOfRing := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A S
  have : Module.Free S Ω[S⁄R] := Module.Free.of_equiv changeOfRing
  rw [(rationalFibre hres).finrank_eq, Module.finrank_baseChange,
    ← changeOfRing.finrank_eq, Module.finrank_baseChange]
  exact Module.finrank_eq_of_rank_eq
    (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential m)

theorem surjective_residueFieldMap_of_section {X Y : Scheme.{u}} (f : X ⟶ Y) (z : Y ⟶ X)
    (hz : z ≫ f = 𝟙 Y) (y : Y) :
    Function.Surjective (f.residueFieldMap (z.base y)) := by
  have onto : Function.Surjective ((z ≫ f).residueFieldMap y) := by
    rw [hz, Scheme.residueFieldMap_id]
    exact Function.surjective_id
  rw [Scheme.residueFieldMap_comp] at onto
  intro a
  obtain ⟨b, hb⟩ := onto (z.residueFieldMap y a)
  exact ⟨b, (z.residueFieldMap y).hom.injective hb⟩

theorem surjective_evaluation_top_Spec_field (K : Type u) [Field K] (y : Spec (CommRingCat.of K)) :
    Function.Surjective ((Spec (CommRingCat.of K)).evaluation ⊤ y trivial) := by
  let : y.asIdeal.IsPrime := y.isPrime
  have : y.asIdeal.IsMaximal := by
    rw [Ideal.eq_bot_of_prime y.asIdeal]
    exact Ideal.bot_isMaximal
  let e := Scheme.Spec.residueFieldIso (CommRingCat.of K) y
  intro a
  obtain ⟨b, hb⟩ := e.symm.commRingCatIsoToRingEquiv.surjective a
  obtain ⟨k, rfl⟩ := Ideal.algebraMap_residueField_surjective y.asIdeal b
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of K)).inv k, ?_⟩
  have h := Scheme.Spec.algebraMap_residueFieldIso_inv (CommRingCat.of K) y
  exact (congrArg (fun g => g.hom k) h).symm.trans hb

theorem main {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
    [Smooth f] [IrreducibleSpace X]
    (z : Spec (CommRingCat.of K) ⟶ X) (hz : z ≫ f = 𝟙 (Spec (CommRingCat.of K))) (n : ℕ)
    (hn : Module.finrank
        (IsLocalRing.ResidueField (X.presheaf.stalk (z.base (IsLocalRing.closedPoint K))))
        (IsLocalRing.CotangentSpace (X.presheaf.stalk (z.base (IsLocalRing.closedPoint K)))) = n) :
    SmoothOfRelativeDimension n f := by
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace f
  let x := z.base (IsLocalRing.closedPoint K)
  obtain ⟨U, -, V, aff, hx, le, chart⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := f) x
  have full : U = ⊤ := (IsLocalRing.closedPoint_mem_iff U).mp (by
    rw [Subsingleton.elim (IsLocalRing.closedPoint K) (f.base x)]
    exact le hx)
  subst U
  let e := Scheme.ΓSpecIso (CommRingCat.of K)
  let A : Type u := ↥(Γ(X, V))
  let S : Type u := ↥(X.presheaf.stalk x)
  let p : V := ⟨x, hx⟩
  let a := e.inv ≫ f.appLE ⊤ V le
  have he : e.inv.hom.IsStandardSmoothOfRelativeDimension 0 :=
    RingHom.IsStandardSmoothOfRelativeDimension.equiv
      (RingEquiv.ofBijective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv))
  let : Algebra K A := a.hom.toAlgebra
  let : Algebra A S := X.presheaf.algebra_section_stalk p
  let : Algebra K S := ((algebraMap A S).comp a.hom).toAlgebra
  have : IsScalarTower K A S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsStandardSmoothOfRelativeDimension d K A := chart.comp he
  have : Nonempty V := ⟨p⟩
  have : Nontrivial A := inferInstance
  have : IsLocalization.AtPrime S (aff.primeIdealOf p).asIdeal := aff.isLocalization_stalk p
  have ev : f.appLE ⊤ V le ≫ X.presheaf.germ V x hx ≫ X.residue x =
      (Spec (CommRingCat.of K)).evaluation ⊤ (f.base x) trivial ≫ f.residueFieldMap x := by
    rw [Scheme.evaluation_naturality f x (V := ⊤) trivial]
    simp only [Scheme.Hom.appLE, Category.assoc]
    rw [TopCat.Presheaf.germ_res_assoc]
    rfl
  have surj : Function.Surjective (algebraMap K (IsLocalRing.ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq K S (IsLocalRing.ResidueField S),
      IsLocalRing.ResidueField.algebraMap_eq]
    change Function.Surjective ((e.inv ≫ f.appLE ⊤ V le ≫ X.presheaf.germ V x hx ≫ X.residue x).hom)
    rw [ev]
    exact (surjective_residueFieldMap_of_section f z hz (IsLocalRing.closedPoint K)).comp
      ((surjective_evaluation_top_Spec_field K (f.base x)).comp
        e.symm.commRingCatIsoToRingEquiv.surjective)
  have dim := finrank_cotangentSpace_eq_of_isLocalization
    (R := K) (S := S) (aff.primeIdealOf p).asIdeal.primeCompl d
    ⟨(algebraMap K (IsLocalRing.ResidueField S)).injective, surj⟩
  exact (dim.symm.trans hn) ▸ hd

end P2mRelDim

theorem _root_.AlgebraicGeometry.smoothOfRelativeDimension_of_finrank_cotangentSpace_eq
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
    [Smooth f] [IrreducibleSpace X]
    (z : Spec (CommRingCat.of K) ⟶ X) (hz : z ≫ f = 𝟙 (Spec (CommRingCat.of K))) (n : ℕ)
    (hn : Module.finrank
        (IsLocalRing.ResidueField (X.presheaf.stalk (z.base (IsLocalRing.closedPoint K))))
        (IsLocalRing.CotangentSpace (X.presheaf.stalk (z.base (IsLocalRing.closedPoint K)))) = n) :
    SmoothOfRelativeDimension n f :=
  P2mRelDim.main f z hz n hn
end smoothOfRelativeDimension_of_finrank_cotangentSpace_eq
end AlgebraicCurves.Geometry.Deformation.Proofs
end ProofImplementation
