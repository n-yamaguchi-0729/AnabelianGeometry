/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Differential bases with a distinguished generator

Keep the generator equation with the basis so that it can be transported
through any number of formally étale extensions.
-/

@[expose] public section

namespace KaehlerDifferential

open scoped Polynomial
open IntermediateField TensorProduct

variable (K : Type*) [Field K]

/-- A basis together with the element whose differential generates it. -/
abbrev GeneratorBasis {R : Type*} [CommRing R] [Algebra K R] (x : R) :=
  {b : Module.Basis (Fin 1) R Ω[R⁄K] // b 0 = D K R x}

/-- Transport a generating differential to an extension. -/
noncomputable def extendGenerator {R : Type*} [CommRing R] [Algebra K R]
    (S : Type*) [CommRing S] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Algebra.FormallyEtale R S] {x : R} (b : GeneratorBasis K x) :
    GeneratorBasis K (algebraMap R S x) := by
  refine ⟨(b.val.baseChange S).map (tensorKaehlerEquivOfFormallyEtale K R S), ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, b.property,
    tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D]

/-- The polynomial variable gives a generating differential. -/
noncomputable def polynomialGenerator : GeneratorBasis K (Polynomial.X : K[X]) := by
  let e := polynomialEquiv K
  refine ⟨(Module.Basis.singleton (Fin 1) K[X]).map e.symm, ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
  exact (show (polynomialEquiv K).symm 1 = D K K[X] Polynomial.X by
    rw [polynomialEquiv_symm, one_smul])

/-- The one-element basis of polynomial differentials. -/
noncomputable def polynomialBasis : Module.Basis (Fin 1) K[X] Ω[K[X]⁄K] :=
  (polynomialGenerator K).val

theorem polynomialBasis_zero : polynomialBasis K 0 = D K K[X] Polynomial.X :=
  (polynomialGenerator K).property

/-- The rational function variable gives a generating differential. -/
noncomputable def rationalGenerator : GeneratorBasis K (RatFunc.X : RatFunc K) := by
  have : Algebra.FormallyEtale K[X] (RatFunc K) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc K) (nonZeroDivisors K[X])
  let b := extendGenerator K (RatFunc K) (polynomialGenerator K)
  refine ⟨b.val, b.property.trans ?_⟩
  rw [RatFunc.algebraMap_X]

/-- The one-element basis of rational function differentials. -/
noncomputable def ratFuncBasis : Module.Basis (Fin 1) (RatFunc K) Ω[(RatFunc K)⁄K] :=
  (rationalGenerator K).val

theorem ratFuncBasis_zero : ratFuncBasis K 0 = D K (RatFunc K) RatFunc.X :=
  (rationalGenerator K).property

variable {F : Type*} [Field F] [Algebra K F]

/-- The generating differential induced by the rational function tower. -/
noncomputable def towerGenerator [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Algebra.IsSeparable (RatFunc K) F] :
    GeneratorBasis K (algebraMap (RatFunc K) F RatFunc.X) := by
  have : Algebra.FormallyEtale (RatFunc K) F := Algebra.FormallyEtale.of_isSeparable _ _
  exact extendGenerator K F (rationalGenerator K)

/-- The differential basis induced by the rational function tower. -/
noncomputable def ratFuncTowerBasis [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Algebra.IsSeparable (RatFunc K) F] : Module.Basis (Fin 1) F Ω[F⁄K] :=
  (towerGenerator K (F := F)).val

theorem ratFuncTowerBasis_zero [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Algebra.IsSeparable (RatFunc K) F] :
    ratFuncTowerBasis K (F := F) 0 = D K F (algebraMap (RatFunc K) F RatFunc.X) :=
  (towerGenerator K (F := F)).property

theorem rank_of_generator {x : F} (b : GeneratorBasis K x) :
    Module.Free F Ω[F⁄K] ∧ Module.finrank F Ω[F⁄K] = 1 := by
  refine ⟨Module.Free.of_basis b.val, ?_⟩
  rw [Module.finrank_eq_card_basis b.val, Fintype.card_fin]

theorem rankOne_ratFunc :
    Module.Free (RatFunc K) Ω[(RatFunc K)⁄K] ∧
      Module.finrank (RatFunc K) Ω[(RatFunc K)⁄K] = 1 :=
  rank_of_generator K (rationalGenerator K)

theorem exists_basis_eq_D_of_separating_transcendental {x : F} (hx : Transcendental K x)
    [Algebra.IsSeparable K⟮x⟯ F] :
    ∃ b : Module.Basis (Fin 1) F Ω[F⁄K], b 0 = D K F x := by
  let e : RatFunc K ≃ₐ[K] K⟮x⟯ := RatFunc.algEquivOfTranscendental x hx
  let f : RatFunc K →ₐ[K] F := (K⟮x⟯).val.comp e.toAlgHom
  let : Algebra (RatFunc K) F := f.toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  have : Algebra.IsSeparable (RatFunc K) F := by
    refine Algebra.IsSeparable.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) ?_
    apply RingHom.ext
    intro u
    change (K⟮x⟯).val (e (e.symm u)) = (K⟮x⟯).val u
    exact congrArg (K⟮x⟯).val (e.apply_symm_apply u)
  have value : algebraMap (RatFunc K) F RatFunc.X = x :=
    RatFunc.algEquivOfTranscendental_X x hx
  let b := towerGenerator K (F := F)
  exact ⟨b.val, b.property.trans (congrArg (D K F) value)⟩

theorem exists_basis_eq_D_of_transcendental (F : Type*) [Field F] [Algebra K F] [CharZero K]
    {t : F} (ht : Transcendental K t) (hfin : FiniteDimensional K⟮t⟯ F) :
    ∃ b : Module.Basis (Fin 1) F Ω[F⁄K], b 0 = D K F t := by
  have : CharZero K⟮t⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮t⟯).injective
  have : FiniteDimensional K⟮t⟯ F := hfin
  have : Algebra.IsAlgebraic K⟮t⟯ F := Algebra.IsAlgebraic.of_finite _ _
  exact exists_basis_eq_D_of_separating_transcendental K ht

theorem exists_unique_smul_D_of_transcendental (x : F) (hx : Transcendental K x)
    [Algebra.IsSeparable K⟮x⟯ F] (ω : Ω[F⁄K]) : ∃! c : F, ω = c • D K F x := by
  obtain ⟨b, hb⟩ := exists_basis_eq_D_of_separating_transcendental K hx
  rw [← hb]
  refine ⟨b.repr ω 0, ?_, ?_⟩
  · simpa only [Fin.sum_univ_one] using (b.sum_repr ω).symm
  · intro c eq
    rw [eq, map_smul, Module.Basis.repr_self, smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]

theorem D_ne_zero_of_transcendental (x : F) (hx : Transcendental K x)
    [Algebra.IsSeparable K⟮x⟯ F] : D K F x ≠ 0 := by
  intro h
  have u := exists_unique_smul_D_of_transcendental K x hx 0
  have h0 : (0 : Ω[F⁄K]) = (0 : F) • D K F x := (zero_smul _ _).symm
  have h1 : (0 : Ω[F⁄K]) = (1 : F) • D K F x := by rw [one_smul, h]
  exact zero_ne_one (u.unique h0 h1)

theorem span_D_eq_top_of_transcendental (x : F) (hx : Transcendental K x)
    [Algebra.IsSeparable K⟮x⟯ F] :
    Submodule.span F ({D K F x} : Set Ω[F⁄K]) = ⊤ := by
  apply top_unique
  intro ω _
  obtain ⟨a, e⟩ := (exists_unique_smul_D_of_transcendental K x hx ω).exists
  exact Submodule.mem_span_singleton.mpr ⟨a, e.symm⟩

end KaehlerDifferential

theorem AlgebraicCurve.kaehlerRankOne_of_transcendental
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    {x : F} (htr : Transcendental K x)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F) :
    Module.Free F Ω[F⁄K] ∧ Module.finrank F Ω[F⁄K] = 1 := by
  have : Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F := hsep
  obtain ⟨basis, value⟩ := KaehlerDifferential.exists_basis_eq_D_of_separating_transcendental K htr
  exact KaehlerDifferential.rank_of_generator K (x := x) ⟨basis, value⟩
