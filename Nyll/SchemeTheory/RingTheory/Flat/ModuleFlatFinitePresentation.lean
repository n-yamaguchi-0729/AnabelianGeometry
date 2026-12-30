/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.TensorProduct.Quotient
public import StacksFrontier.AlgebraicGeometry.Flatness.EssentialFinitePresentation
public import StacksFrontier.RingTheory.FinitePresentation.FiniteTypeDescent
public import StacksFrontier.RingTheory.Flat.FibrewiseCriterionEssFP
import Nyll.SchemeTheory.RingTheory.Localization.FiberLocalizationQuotient
import StacksFrontier.RingTheory.Spectrum.Prime.FiberLocalization
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewisePoint

/-! # Flatness from the geometric fibers of a tower of affine algebras -/

public section

open TensorProduct IsLocalRing FiberLocalizationQuotient

/-- Maps out of a fiber are determined by their values on the original algebra.
The coefficient map is forced by the epimorphism to the residue field. -/
private theorem fiberExt {R A T : Type*} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] (p : Ideal R) [p.IsPrime] (f g : p.Fiber A →+* T)
    (h : ∀ a : A, f ((1 : p.ResidueField) ⊗ₜ[R] a) = g (1 ⊗ₜ[R] a)) : f = g := by
  let i := (Algebra.TensorProduct.includeLeft : p.ResidueField →ₐ[R] p.Fiber A).toRingHom
  have coeff : f.comp i = g.comp i := by
    apply Ideal.ResidueField.ringHom_ext
    apply RingHom.ext
    intro r
    change f (algebraMap R p.ResidueField r ⊗ₜ[R] (1 : A)) =
      g (algebraMap R p.ResidueField r ⊗ₜ[R] (1 : A))
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    exact h _
  apply RingHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x a =>
    have split : x ⊗ₜ[R] a = i x * ((1 : p.ResidueField) ⊗ₜ[R] a) := by
      change _ = (x ⊗ₜ[R] (1 : A)) * _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hx : f (i x) = g (i x) := RingHom.congr_fun coeff x
    rw [split, map_mul, map_mul, hx, h]

/-- Stacks 0H9M identifies the two primes of the fibers which give the local
quotients. Compare their localization maps just on the right-hand factors. -/
private theorem flatOnLocalQuotients
    {R A B U V : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing U] [CommRing V]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra A U] [Algebra B V] [Algebra U V] [Algebra A V]
    [IsScalarTower A U V] [IsScalarTower A B V]
    (p : Ideal R) [p.IsPrime] (P : Ideal A) [P.IsPrime] [P.LiesOver p]
    (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p]
    [IsLocalization.AtPrime U P] [IsLocalization.AtPrime V Q]
    (flat : (Algebra.TensorProduct.map (AlgHom.id p.ResidueField p.ResidueField)
      (IsScalarTower.toAlgHom R A B)).toRingHom.Flat)
    {I : Ideal U} {J : Ideal V}
    (hi : I = (p.map (algebraMap R A)).map (algebraMap A U))
    (hj : J = (p.map (algebraMap R B)).map (algebraMap B V))
    (f : U ⧸ I →+* V ⧸ J)
    (compat : ∀ x, f (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J (algebraMap U V x)) :
    f.Flat := by
  subst I
  subst J
  let i := localizationQuotientMap p P U
  let j := localizationQuotientMap p Q V
  let g := (Algebra.TensorProduct.map (AlgHom.id p.ResidueField p.ResidueField)
    (IsScalarTower.toAlgHom R A B)).toRingHom
  have square : f.comp i = j.comp g := by
    apply fiberExt p
    intro a
    change f (localizationQuotientMap p P U (1 ⊗ₜ[R] a)) = localizationQuotientMap p Q V
      (Algebra.TensorProduct.map (AlgHom.id p.ResidueField p.ResidueField)
        (IsScalarTower.toAlgHom R A B) (1 ⊗ₜ[R] a))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, localizationQuotientMap_one_tmul,
      localizationQuotientMap_one_tmul, compat, IsScalarTower.toAlgHom_apply,
      ← IsScalarTower.algebraMap_apply A U V, ← IsScalarTower.algebraMap_apply A B V]
  let X := U ⧸ (p.map (algebraMap R A)).map (algebraMap A U)
  let Y := V ⧸ (p.map (algebraMap R B)).map (algebraMap B V)
  let : Algebra (p.Fiber A) X := i.toAlgebra
  let : Algebra (p.Fiber B) Y := j.toAlgebra
  let : Algebra X Y := f.toAlgebra
  let : Algebra (p.Fiber A) Y := (f.comp i).toAlgebra
  have li := isLocalization_localizationQuotientMap p P (Ideal.Fiber.primeOfLiesOver p P) U
    (Ideal.Fiber.comap_primeOfLiesOver p P)
  have lj := isLocalization_localizationQuotientMap p Q (Ideal.Fiber.primeOfLiesOver p Q) V
    (Ideal.Fiber.comap_primeOfLiesOver p Q)
  have right : j.Flat := IsLocalization.flat Y (Ideal.Fiber.primeOfLiesOver p Q).primeCompl
  have composite : (f.comp i).Flat := by rw [square]; exact flat.comp right
  let : IsScalarTower (p.Fiber A) X Y := IsScalarTower.of_algebraMap_eq' rfl
  exact (Module.flat_iff_of_isLocalization (S := X)
    (p := (Ideal.Fiber.primeOfLiesOver p P).primeCompl) (M := Y)).mpr composite

/-- A map between finitely presented algebras is flat if its target is flat over the base
and the induced map over every prime residue field of the base is flat. -/
theorem Module.Flat.of_finitePresentation_of_forall_flat_residueField_tensorProduct
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.FinitePresentation R A] [Algebra.FinitePresentation R B] [Module.Flat R B]
    (hfib : ∀ (p : Ideal R) [p.IsPrime],
      (Algebra.TensorProduct.map (AlgHom.id p.ResidueField p.ResidueField)
        (IsScalarTower.toAlgHom R A B)).toRingHom.Flat) :
    Module.Flat A B := by
  refine Module.flat_of_isLocalized_maximal B B (fun Q _ => Localization.AtPrime Q)
    (fun Q _ => Algebra.linearMap B _) ?_
  intro Q hQ
  let p := Q.under R
  let P := Q.under A
  let : P.LiesOver p := ⟨(Ideal.under_under (A := R) (B := A) Q).symm⟩
  let Rp := Localization.AtPrime p
  let U := Localization.AtPrime P
  let V := Localization.AtPrime Q
  let : Algebra Rp U := Localization.AtPrime.algebraOfLiesOver p P
  let : Algebra U V := Localization.AtPrime.algebraOfLiesOver P Q
  let : Algebra Rp V := Localization.AtPrime.algebraOfLiesOver p Q
  let : IsLocalHom (algebraMap Rp U) := Localization.isLocalHom_localRingHom _ _ _ _
  let : IsLocalHom (algebraMap U V) := Localization.isLocalHom_localRingHom _ _ _ _
  let : Algebra.EssFiniteType A U := Algebra.EssFiniteType.of_isLocalization U P.primeCompl
  let : Algebra.EssFiniteType R U := Algebra.EssFiniteType.comp R A U
  let : Algebra.EssFiniteType Rp U := Algebra.EssFiniteType.of_comp R Rp U
  have presentation : (algebraMap Rp V).EssentiallyOfFinitePresentation := by
    let C := Rp ⊗[R] B
    let : Algebra B C := Algebra.TensorProduct.rightAlgebra
    let W := Algebra.algebraMapSubmonoid B p.primeCompl
    have le : W ≤ Q.primeCompl := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    have : IsLocalization W C := IsLocalization.tensorRight Rp p.primeCompl
    let : Algebra C V :=
      IsLocalization.localizationAlgebraOfSubmonoidLe C V W Q.primeCompl le
    have : IsScalarTower B C V :=
      IsLocalization.localization_isScalarTower_of_submonoid_le C V W Q.primeCompl le
    have : IsLocalization (Q.primeCompl.map (algebraMap B C)) V :=
      IsLocalization.isLocalization_of_submonoid_le C V W Q.primeCompl le
    have : IsScalarTower Rp C V := by
      refine IsScalarTower.of_algebraMap_eq' (R := Rp) (S := C) (A := V) ?_
      apply IsLocalization.ringHom_ext p.primeCompl
      rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq R Rp C,
        IsScalarTower.algebraMap_eq R B C, ← RingHom.comp_assoc,
        ← IsScalarTower.algebraMap_eq R Rp V, ← IsScalarTower.algebraMap_eq B C V,
        ← IsScalarTower.algebraMap_eq R B V]
    exact RingHom.EssentiallyOfFinitePresentation.of_isLocalization (C := C)
      (Q.primeCompl.map (algebraMap B C))
  let : Module.Flat A U := IsLocalization.flat U P.primeCompl
  let : Module.Flat B V := IsLocalization.flat V Q.primeCompl
  have overBase : Module.Flat Rp V :=
    (Module.flat_iff_of_isLocalization (S := Rp) (p := p.primeCompl) (M := V)).mpr
      (Module.Flat.trans R B V)
  suffices Module.Flat U V from Module.Flat.trans A U V
  refine ((Stacks.Flatness.flat_and_flat_quotient_smul_top_iff
    (A := U) (B := V) (M := V) presentation).mp ⟨overBase, ?_⟩).2
  let I := (maximalIdeal Rp).map (algebraMap Rp U)
  let J := (maximalIdeal Rp).map (algebraMap Rp V)
  have extend : I.map (algebraMap U V) = J := by
    unfold I J
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq Rp U V]
  let : Algebra (U ⧸ I) (V ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp extend.le)
  have source := maximalIdeal_map_eq (B := A) p U Rp (algebraMap Rp U)
    ((IsScalarTower.algebraMap_eq R Rp U).symm.trans (IsScalarTower.algebraMap_eq R A U))
  have target := maximalIdeal_map_eq (B := B) p V Rp (algebraMap Rp V)
    ((IsScalarTower.algebraMap_eq R Rp V).symm.trans (IsScalarTower.algebraMap_eq R B V))
  let : Module.Flat (U ⧸ I) (V ⧸ J) := RingHom.flat_algebraMap_iff.mp
    (flatOnLocalQuotients p P Q (hfib p) source target (algebraMap (U ⧸ I) (V ⧸ J))
      (fun _ => Ideal.quotientMap_mk ..))
  let : IsScalarTower U (U ⧸ I) (V ⧸ J) :=
    IsScalarTower.of_algebraMap_eq (R := U) (S := U ⧸ I) (A := V ⧸ J) fun _ => rfl
  have rel : I • (⊤ : Submodule U V) = J.restrictScalars U := by
    rw [Ideal.smul_top_eq_map, extend]
  let e := (Submodule.quotEquivOfEq _ _ rel).trans (Submodule.Quotient.restrictScalarsEquiv U J)
  exact Module.Flat.of_linearEquiv
    (e.extendScalarsOfSurjective (S := U ⧸ I) Ideal.Quotient.mk_surjective)
