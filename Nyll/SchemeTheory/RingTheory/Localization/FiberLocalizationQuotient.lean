/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Localization.Ideal
public import StacksFrontier.RingTheory.Spectrum.Prime.FiberLocalization

/-!
# Local rings of a fibre

Use the composite equivalence of Stacks 0H9M. Transport only its target
to the supplied localization and record its value on elements of the
original algebra. This determines the structural map needed for flatness.
-/

@[expose] public section

noncomputable section

universe u v w

open TensorProduct

namespace FiberLocalizationQuotient

theorem quotientComposite_eq_zero
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) (Bq : Type w) [CommRing Bq] [Algebra B Bq]
    (a : A) (ha : a ∈ p) :
    ((Ideal.Quotient.mk ((p.map (algebraMap A B)).map (algebraMap B Bq))).comp
      ((algebraMap B Bq).comp (algebraMap A B))) a = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [Ideal.map_map]
  exact Ideal.mem_map_of_mem _ ha

/-- Base change of the quotient homomorphism. -/
noncomputable def quotientMap
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) (Bq : Type w) [CommRing Bq] [Algebra B Bq] :
    A ⧸ p →+* Bq ⧸ (p.map (algebraMap A B)).map (algebraMap B Bq) :=
  Ideal.quotientMap _ ((algebraMap B Bq).comp (algebraMap A B))
    (Ideal.map_le_iff_le_comap.mp (Ideal.map_map _ _).ge)

theorem quotientMap_isUnit
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p]
    (Bq : Type w) [CommRing Bq] [Algebra B Bq] [IsLocalization.AtPrime Bq q]
    (y : nonZeroDivisors (A ⧸ p)) : IsUnit (quotientMap (B := B) p Bq y) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective y.val
  have h : algebraMap A B a ∈ q.primeCompl := by
    intro hq
    apply mem_nonZeroDivisors_iff_ne_zero.mp y.property
    rw [← ha, Ideal.Quotient.eq_zero_iff_mem, Ideal.LiesOver.over (P := q) (p := p)]
    exact hq
  rw [← ha, quotientMap, Ideal.quotientMap_mk]
  exact (IsLocalization.map_units Bq (⟨_, h⟩ : q.primeCompl)).map (Ideal.Quotient.mk _)

section Comparison

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime]

private theorem towerValue {R C X Y Z : Type*}
    [CommRing R] [CommRing C] [CommRing X] [CommRing Y] [CommRing Z]
    [Algebra R C] [Algebra R X] [Algebra R Y] [Algebra R Z]
    [Algebra C Y] [Algebra C Z] [IsScalarTower R C Y] [IsScalarTower R C Z]
    (e : X ≃ₐ[R] Y) (f : Y ≃ₐ[C] Z) (r : R) :
    f (e (algebraMap R X r)) = algebraMap R Z r := by
  rw [e.commutes, IsScalarTower.algebraMap_apply R C Y, f.commutes,
    ← IsScalarTower.algebraMap_apply]

private theorem stalkValue [q.LiesOver p] (Q : Ideal (p.Fiber B)) [Q.IsPrime]
    (h : Q.comap (RingHomClass.toRingHom Algebra.TensorProduct.includeRight) = q) (b : B) :
    Ideal.Fiber.localizationAlgEquivQuotientOfComapEq p q Q h
      (algebraMap _ (Localization.AtPrime Q) ((1 : p.ResidueField) ⊗ₜ[A] b)) =
      Ideal.Quotient.mk _ (algebraMap B (Localization.AtPrime q) b) := by
  subst q
  let : Algebra B (p.Fiber B) := Algebra.TensorProduct.rightAlgebra
  let r := Q.comap (RingHomClass.toRingHom Algebra.TensorProduct.includeRight)
  let D := Localization.AtPrime r
  let I := (p.map (algebraMap A B)).map (algebraMap B D)
  have hbase :
      Ideal.Fiber.algEquivAux₂ p Q
        (algebraMap _ (Localization.AtPrime Q) ((1 : p.ResidueField) ⊗ₜ[A] b)) =
        Ideal.Quotient.mk I (algebraMap B D b) := by
    change Ideal.Fiber.algEquivAux₂ p Q
      (algebraMap _ (Localization.AtPrime Q) (algebraMap B (p.Fiber B) b)) =
        algebraMap B (D ⧸ I) b
    rw [← IsScalarTower.algebraMap_apply B (p.Fiber B) (Localization.AtPrime Q)]
    let C := B ⧸ p.map (algebraMap A B)
    let e := Ideal.Fiber.algEquivAux₁ (S := B) p
    let Q' := Q.comap (RingHomClass.toRingHom (AlgHom.ofClass e.symm))
    let Y := Localization.AtPrime Q'
    have : IsLocalization (Algebra.algebraMapSubmonoid C r.primeCompl) Y := by
      have : (Q'.under C).LiesOver r :=
        Ideal.under_liesOver_of_liesOver C Q' (Q.under B)
      have := Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective
        (Q'.under C) r Ideal.Quotient.mk_surjective
      convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        (Algebra.algebraMapSubmonoid C (Algebra.algebraMapSubmonoid B p.primeCompl)) Y Q'
    exact towerValue (R := B) (C := C) (X := Localization.AtPrime Q) (Y := Y) (Z := D ⧸ I)
      (Localization.localAlgEquiv Q' Q e.symm rfl).symm
      (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid C r.primeCompl) Y (D ⧸ I)) b
  dsimp only [Ideal.Fiber.localizationAlgEquivQuotientOfComapEq, AlgEquiv.trans_apply]
  rw [hbase, Ideal.quotientEquivAlgOfEq_mk]

variable [q.LiesOver p] (Bq : Type w) [CommRing Bq] [Algebra B Bq] [IsLocalization.AtPrime Bq q]

/-- Stacks 0H9M transported to an arbitrary localization at the chosen prime. -/
def comparison :
    Localization.AtPrime (Ideal.Fiber.primeOfLiesOver p q) ≃+*
      Bq ⧸ (p.map (algebraMap A B)).map (algebraMap B Bq) :=
  let e := IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) Bq
  (Ideal.Fiber.localizationPrimeOfLiesOverAlgEquivQuotient p q).toRingEquiv.trans
    (Ideal.quotientEquiv (p.map (algebraMap A (Localization.AtPrime q)))
      ((p.map (algebraMap A B)).map (algebraMap B Bq)) e.toRingEquiv (by
      rw [Ideal.map_map, Ideal.map_map, IsScalarTower.algebraMap_eq A B (Localization.AtPrime q),
        ← RingHom.comp_assoc]
      have h : e.toRingEquiv.toRingHom.comp (algebraMap B (Localization.AtPrime q)) =
          algebraMap B Bq := RingHom.ext e.commutes
      erw [h]))

end Comparison

/-- The canonical map to the stalk followed by Stacks 0H9M. -/
noncomputable def localizationQuotientMap
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p]
    (Bq : Type w) [CommRing Bq] [Algebra B Bq] [IsLocalization.AtPrime Bq q] :
    p.Fiber B →+* Bq ⧸ (p.map (algebraMap A B)).map (algebraMap B Bq) :=
  (comparison p q Bq).toRingHom.comp
    (algebraMap (p.Fiber B) (Localization.AtPrime (Ideal.Fiber.primeOfLiesOver p q)))

/-- Restrict the fibre homomorphism to its left tensor factor. -/
noncomputable def residueFieldMap
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p]
    (Bq : Type w) [CommRing Bq] [Algebra B Bq] [IsLocalization.AtPrime Bq q] :
    p.ResidueField →+* Bq ⧸ (p.map (algebraMap A B)).map (algebraMap B Bq) :=
  (localizationQuotientMap p q Bq).comp Algebra.TensorProduct.includeLeftRingHom

theorem localizationQuotientMap_one_tmul
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p]
    (Bq : Type w) [CommRing Bq] [Algebra B Bq] [IsLocalization.AtPrime Bq q]
    (b : B) :
    localizationQuotientMap p q Bq ((1 : p.ResidueField) ⊗ₜ[A] b) =
      Ideal.Quotient.mk ((p.map (algebraMap A B)).map (algebraMap B Bq))
        (algebraMap B Bq b) := by
  change comparison p q Bq (algebraMap _ _ ((1 : p.ResidueField) ⊗ₜ[A] b)) = _
  simp only [comparison, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
    Ideal.Fiber.localizationPrimeOfLiesOverAlgEquivQuotient, stalkValue,
    Ideal.quotientEquiv_mk, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]

theorem isLocalization_localizationQuotientMap
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p]
    (Q : Ideal (p.Fiber B)) [Q.IsPrime]
    (Bq : Type w) [CommRing Bq] [Algebra B Bq] [IsLocalization.AtPrime Bq q]
    (hQq : Q.comap (RingHomClass.toRingHom Algebra.TensorProduct.includeRight) = q) :
    @IsLocalization (p.Fiber B) _ Q.primeCompl
      (Bq ⧸ (p.map (algebraMap A B)).map (algebraMap B Bq)) _
      (localizationQuotientMap p q Bq).toAlgebra := by
  have heq : Q = Ideal.Fiber.primeOfLiesOver p q := by
    let e := PrimeSpectrum.primesOverOrderIsoFiber A B p
    have hp : e.symm ⟨Q, inferInstance⟩ = ⟨q, inferInstance, inferInstance⟩ := by
      apply Subtype.ext
      dsimp only [e]
      rw [PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply]
      exact hQq
    exact congrArg PrimeSpectrum.asIdeal (e.symm_apply_eq.mp hp)
  subst Q
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    (Ideal.Fiber.primeOfLiesOver p q).primeCompl (comparison p q Bq)).mp inferInstance

section MaximalIdeal

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable (p : Ideal A) [p.IsPrime]
variable (Bq : Type w) [CommRing Bq] [Algebra B Bq]

theorem maximalIdeal_map_eq
    (Ap : Type*) [CommRing Ap] [Algebra A Ap] [IsLocalization.AtPrime Ap p]
    [IsLocalRing Ap] (g : Ap →+* Bq)
    (hg : g.comp (algebraMap A Ap) = (algebraMap B Bq).comp (algebraMap A B)) :
    (IsLocalRing.maximalIdeal Ap).map g =
      (p.map (algebraMap A B)).map (algebraMap B Bq) := by
  calc
    _ = p.map (g.comp (algebraMap A Ap)) := by
      rw [← Ideal.map_map, IsLocalization.AtPrime.map_eq_maximalIdeal]
    _ = _ := by rw [hg, Ideal.map_map]

end MaximalIdeal

end FiberLocalizationQuotient

end
