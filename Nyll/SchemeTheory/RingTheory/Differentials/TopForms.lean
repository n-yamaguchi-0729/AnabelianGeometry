/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerTopBasis
public import StacksFrontier.LinearAlgebra.ExteriorPower.Localization
import StacksFrontier.RingTheory.Kaehler.BaseChange
import StacksFrontier.Algebra.Module.RankOneGenerator

/-!
# Orders and change of scalars for top differential forms

Localize the rank-one exterior power itself. Its basis transports directly,
both on a principal open and over the fraction field.
-/

@[expose] public noncomputable section

universe u

namespace NeronModelInfra.TopFormOrder

section
variable (R' K' O F : Type u) [CommRing R'] [CommRing K'] [Algebra R' K']
  [CommRing O] [Algebra R' O] [CommRing F] [Algebra O F] [Algebra K' F] [Algebra R' F]
  [IsScalarTower R' O F] [IsScalarTower R' K' F] (d : ℕ)

/-- Restrict the scalar action along the given ring map. -/
abbrev moduleAlong (N : Type u) [AddCommGroup N] [Module F N] : Module O N :=
  Module.compHom N (algebraMap O F)

/-- Keep the source scalar action on the target definitionally equal to
restriction along the algebra map, even when another tower is available. -/
def restrictOutput {N V : Type u} [AddCommGroup N] [AddCommGroup V]
    [Module O N] [Module O V] [Module F V] [IsScalarTower O F V]
    (a : N [⋀^Fin d]→ₗ[O] V) :
    let _ : Module O V := moduleAlong O F V
    N [⋀^Fin d]→ₗ[O] V := by
  have eq : moduleAlong O F V = (inferInstance : Module O V) :=
    Module.ext' _ _ fun r v => IsScalarTower.algebraMap_smul F r v
  rw [eq]
  exact a

/-- The alternating map on the top exterior power after restriction of scalars. -/
def ιMultiAlong :
    let _ : Module O (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
    (Ω[O⁄R']) [⋀^Fin d]→ₗ[O] (⋀[F]^d (Ω[F⁄K'])) :=
  restrictOutput O F d (IsLocalization.exteriorPowerAlt F (KaehlerDifferential.map R' K' O F) d)

/-- The induced map on top forms. -/
def topFormMap :
    let _ : Module O (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
    ⋀[O]^d (Ω[O⁄R']) →ₗ[O] ⋀[F]^d (Ω[F⁄K']) :=
  exteriorPower.alternatingMapLinearEquiv (ιMultiAlong R' K' O F d)

/-- Top forms defined over the integral model. -/
def integralTopForms :
    let _ : Module O (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
    Submodule O (⋀[F]^d (Ω[F⁄K'])) :=
  LinearMap.range (topFormMap R' K' O F d)

end

section
variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (L : Type u) [Field L] [Algebra O L] [IsFractionRing O L]

/-- The maximal spectrum of the chosen ring. -/
abbrev maximalSpectrum : IsDedekindDomain.HeightOneSpectrum O :=
  IsDiscreteValuationRing.maximalIdeal O

/-- The additive order at a maximal ideal. -/
def addOrd (a : L) : ℤ := -WithZero.log ((maximalSpectrum O).valuation L a)

theorem addOrd_zero : addOrd O L 0 = 0 := by
  rw [addOrd, map_zero, WithZero.log_zero, neg_zero]

/-- Read off the order of a coordinate in a principal lattice. -/
def latticeOrder {V : Type u} [AddCommGroup V] [Module O V] [Module L V]
    (Λ : Submodule O V) (x : V) : ℤ :=
  open scoped Classical in
  if h : ∃ y : V, Λ = Submodule.span O {y} ∧ ∃ c : L, x = c • y then
    addOrd O L h.choose_spec.2.choose
  else 0

theorem addOrd_uniformizer (ϖ : O) (hϖ : IsLocalRing.maximalIdeal O = Ideal.span {ϖ}) :
    addOrd O L (algebraMap O L ϖ) = 1 := by
  have h : ϖ ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_zero] at hϖ
    exact (maximalSpectrum O).ne_bot hϖ
  simp only [addOrd, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    (maximalSpectrum O).intValuation_singleton h hϖ]
  change -(-1 : ℤ) = 1
  exact neg_neg 1

theorem addOrd_uniformizer_sq (ϖ : O) (hϖ : IsLocalRing.maximalIdeal O = Ideal.span {ϖ}) :
    addOrd O L (algebraMap O L ϖ ^ 2) = 2 := by
  have h := addOrd_uniformizer O L ϖ hϖ
  unfold addOrd at *
  rw [map_pow, WithZero.log_pow, two_smul, neg_add, h]
  rfl

end

/-- The order of a top form. -/
def ord (R K O : Type u) [CommRing R] [CommRing K] [Algebra R K]
    [CommRing O] [Algebra R O] (d : ℕ) [IsDomain O] [IsDiscreteValuationRing O]
    (L : Type u) [Field L] [Algebra O L] [IsFractionRing O L] [Algebra K L] [Algebra R L]
    [IsScalarTower R O L] [IsScalarTower R K L] (ω : ⋀[L]^d (Ω[L⁄K])) : ℤ :=
  let _ := moduleAlong O L (⋀[L]^d (Ω[L⁄K]))
  latticeOrder O L (integralTopForms R K O L d) ω

end NeronModelInfra.TopFormOrder

open NeronModelInfra.TopFormOrder

namespace AbelianVarieties.NOSProofs.TopFormValuation.OCA

open IsDedekindDomain.HeightOneSpectrum

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (L : Type u) [Field L] [Algebra O L] [IsFractionRing O L]

theorem addOrd_mul {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    addOrd O L (a * b) = addOrd O L a + addOrd O L b := by
  let v := (maximalSpectrum O).valuation L
  unfold addOrd
  rw [map_mul, WithZero.log_mul (v.ne_zero_iff.mpr ha) (v.ne_zero_iff.mpr hb), neg_add]

theorem addOrd_algebraMap_nonneg (x : O) : 0 ≤ addOrd O L (algebraMap O L x) := by
  by_cases hx : x = 0
  · rw [hx, map_zero, addOrd_zero]
  rw [addOrd, valuation_of_algebraMap, neg_nonneg,
    WithZero.log_le_iff_le_exp (intValuation_ne_zero _ _ hx), WithZero.exp_zero]
  exact (maximalSpectrum O).intValuation_le_one x

theorem addOrd_algebraMap_eq_zero_iff {x : O} (hx : x ≠ 0) :
    addOrd O L (algebraMap O L x) = 0 ↔ IsUnit x := by
  rw [addOrd, valuation_of_algebraMap, neg_eq_zero, ← WithZero.exp_injective.eq_iff,
    WithZero.exp_log (intValuation_ne_zero _ _ hx), WithZero.exp_zero, intValuation_eq_one_iff]
  change x ∉ IsLocalRing.maximalIdeal O ↔ IsUnit x
  exact not_not

end AbelianVarieties.NOSProofs.TopFormValuation.OCA

open AbelianVarieties.NOSProofs.TopFormValuation

namespace NeronModelInfra.TopFormOrder

theorem addOrd_mul_and_nonneg_and_eq_zero_iff_and_uniformizer
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (L : Type u) [Field L] [Algebra O L] [IsFractionRing O L] :
    (∀ a b : L, a ≠ 0 → b ≠ 0 → addOrd O L (a * b) = addOrd O L a + addOrd O L b) ∧
    (∀ x : O, 0 ≤ addOrd O L (algebraMap O L x)) ∧
    (∀ x : O, x ≠ 0 → (addOrd O L (algebraMap O L x) = 0 ↔ IsUnit x)) ∧
    (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R' O]
      [IsLocalHom (algebraMap R' O)],
      Ideal.map (algebraMap R' O) (IsLocalRing.maximalIdeal R') = IsLocalRing.maximalIdeal O →
      ∀ π : R', IsLocalRing.maximalIdeal R' = Ideal.span {π} →
        addOrd O L (algebraMap O L (algebraMap R' O π)) = 1) := by
  refine ⟨fun _ _ => OCA.addOrd_mul O L, OCA.addOrd_algebraMap_nonneg O L,
    fun _ => OCA.addOrd_algebraMap_eq_zero_iff O L, ?_⟩
  intro R _ _ _ _ _ h π hπ
  rw [hπ, Ideal.map_span, Set.image_singleton] at h
  exact addOrd_uniformizer O L _ h.symm

end NeronModelInfra.TopFormOrder

namespace AbelianVarieties.NOSProofs.TopFormComposition.BenchOTFMComp

open KaehlerDifferential

theorem kaehlerMap_kaehlerMap
    (R₁ R₂ R₃ O₁ O₂ O₃ : Type u) [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [CommRing O₁] [CommRing O₂] [CommRing O₃]
    [Algebra R₁ R₂] [Algebra R₂ R₃] [Algebra R₁ R₃] [IsScalarTower R₁ R₂ R₃]
    [Algebra R₁ O₁] [Algebra R₂ O₂] [Algebra R₃ O₃]
    [Algebra O₁ O₂] [Algebra O₂ O₃] [Algebra O₁ O₃] [IsScalarTower O₁ O₂ O₃]
    [Algebra R₁ O₂] [IsScalarTower R₁ O₁ O₂] [IsScalarTower R₁ R₂ O₂]
    [Algebra R₂ O₃] [IsScalarTower R₂ O₂ O₃] [IsScalarTower R₂ R₃ O₃]
    [Algebra R₁ O₃] [IsScalarTower R₁ O₁ O₃] [IsScalarTower R₁ R₃ O₃]
    (x : Ω[O₁⁄R₁]) :
    KaehlerDifferential.map R₂ R₃ O₂ O₃ (KaehlerDifferential.map R₁ R₂ O₁ O₂ x) =
      KaehlerDifferential.map R₁ R₃ O₁ O₃ x := by
  suffices (KaehlerDifferential.map R₂ R₃ O₂ O₃).restrictScalars O₁ ∘ₗ
      KaehlerDifferential.map R₁ R₂ O₁ O₂ = KaehlerDifferential.map R₁ R₃ O₁ O₃ from
    DFunLike.congr_fun this x
  refine LinearMap.ext_on_range (span_range_derivation R₁ O₁) fun a => ?_
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_D,
    IsScalarTower.algebraMap_apply O₁ O₂ O₃]

theorem topFormMap_ιMulti (R' K' O F : Type u) [CommRing R'] [CommRing K'] [Algebra R' K']
    [CommRing O] [Algebra R' O] [CommRing F] [Algebra O F] [Algebra K' F] [Algebra R' F]
    [IsScalarTower R' O F] [IsScalarTower R' K' F] (d : ℕ) (v : Fin d → Ω[O⁄R']) :
    topFormMap R' K' O F d (exteriorPower.ιMulti O d v) =
      exteriorPower.ιMulti F d (fun i => KaehlerDifferential.map R' K' O F (v i)) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (ιMultiAlong R' K' O F d) v

end AbelianVarieties.NOSProofs.TopFormComposition.BenchOTFMComp

namespace NeronModelInfra.TopFormOrder

open AbelianVarieties.NOSProofs.TopFormComposition.BenchOTFMComp

theorem topFormMap_topFormMap
    (R₁ R₂ R₃ O₁ O₂ O₃ : Type u) [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [CommRing O₁] [CommRing O₂] [CommRing O₃]
    [Algebra R₁ R₂] [Algebra R₂ R₃] [Algebra R₁ R₃] [IsScalarTower R₁ R₂ R₃]
    [Algebra R₁ O₁] [Algebra R₂ O₂] [Algebra R₃ O₃]
    [Algebra O₁ O₂] [Algebra O₂ O₃] [Algebra O₁ O₃] [IsScalarTower O₁ O₂ O₃]
    [Algebra R₁ O₂] [IsScalarTower R₁ O₁ O₂] [IsScalarTower R₁ R₂ O₂]
    [Algebra R₂ O₃] [IsScalarTower R₂ O₂ O₃] [IsScalarTower R₂ R₃ O₃]
    [Algebra R₁ O₃] [IsScalarTower R₁ O₁ O₃] [IsScalarTower R₁ R₃ O₃]
    (d : ℕ) (η : ⋀[O₁]^d (Ω[O₁⁄R₁])) :
    topFormMap R₂ R₃ O₂ O₃ d (topFormMap R₁ R₂ O₁ O₂ d η) = topFormMap R₁ R₃ O₁ O₃ d η := by
  let _ := moduleAlong O₁ O₂ (⋀[O₂]^d (Ω[O₂⁄R₂]))
  let _ := moduleAlong O₁ O₃ (⋀[O₃]^d (Ω[O₃⁄R₃]))
  let _ := moduleAlong O₂ O₃ (⋀[O₃]^d (Ω[O₃⁄R₃]))
  let g := topFormMap R₂ R₃ O₂ O₃ d
  let f := topFormMap R₁ R₂ O₁ O₂ d
  let comp : (⋀[O₁]^d (Ω[O₁⁄R₁])) →ₗ[O₁] (⋀[O₃]^d (Ω[O₃⁄R₃])) :=
    { toFun := fun x => g (f x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by
        rw [map_smul]
        change g (algebraMap O₁ O₂ r • f x) = algebraMap O₁ O₃ r • g (f x)
        rw [map_smul, IsScalarTower.algebraMap_apply O₁ O₂ O₃]
        rfl }
  suffices comp = topFormMap R₁ R₃ O₁ O₃ d from DFunLike.congr_fun this η
  apply LinearMap.ext_on_range (exteriorPower.ιMulti_span _ _ _)
  intro v
  dsimp only [comp, g, f, LinearMap.coe_mk, AddHom.coe_mk]
  rw [topFormMap_ιMulti,
    topFormMap_ιMulti, topFormMap_ιMulti]
  exact congrArg (exteriorPower.ιMulti O₃ d)
    (funext fun i => kaehlerMap_kaehlerMap R₁ R₂ R₃ O₁ O₂ O₃ (v i))

/-- Localization of the top power commutes with a simultaneous localization
of the coefficient ring. -/
private theorem local_generator
    (R K O F : Type u) [CommRing R] [CommRing K] [Algebra R K]
    [CommRing O] [Algebra R O] [CommRing F] [Algebra O F] [Algebra K F] [Algebra R F]
    [IsScalarTower R O F] [IsScalarTower R K F]
    (S : Submonoid R) [IsLocalization S K] (M : Submonoid O) [IsLocalization M F]
    (d : ℕ) (b : Module.Basis (Fin d) O (Ω[O⁄R])) :
    ∃ c : Module.Basis (Fin 1) F (⋀[F]^d (Ω[F⁄K])),
      c 0 = topFormMap R K O F d (exteriorPower.ιMulti O d b) := by
  have h : IsLocalizedModule M (KaehlerDifferential.map R K O F) := by
    have eq : KaehlerDifferential.map R K O F =
        (KaehlerDifferential.map R K F F).restrictScalars O ∘ₗ
          KaehlerDifferential.map R R O F :=
      LinearMap.ext fun x => (kaehlerMap_kaehlerMap R R K O F F x).symm
    rw [eq]
    exact (IsLocalizedModule.comp_iff_of_bijective_left M
      ((KaehlerDifferential.map R K F F).restrictScalars O)
      (omega_localization_base R F S K)).mpr (KaehlerDifferential.isLocalizedModule_map R O F M)
  let c := (Stacks.ExteriorPower.topBasis b).ofIsLocalizedModule F M
    (IsLocalization.exteriorPowerMap F (KaehlerDifferential.map R K O F) d)
  refine ⟨c, ?_⟩
  unfold c
  rw [Module.Basis.ofIsLocalizedModule_apply, Stacks.ExteriorPower.topBasis_apply,
    IsLocalization.exteriorPowerMap_ιMulti, topFormMap_ιMulti]

theorem topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq
    (R K O F : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing O] [IsDomain O] [Algebra R O] [Field F] [Algebra O F] [IsFractionRing O F]
    [Algebra K F] [Algebra R F] [IsScalarTower R O F] [IsScalarTower R K F]
    (d : ℕ) (b : Module.Basis (Fin d) O (Ω[O⁄R])) :
    let _ : Module O (⋀[F]^d (Ω[F⁄K])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K]))
    topFormMap R K O F d (exteriorPower.ιMulti O d b) ≠ 0 ∧
      ∀ ω : ⋀[F]^d (Ω[F⁄K]), ∃ a : F,
        ω = a • topFormMap R K O F d (exteriorPower.ιMulti O d b) := by
  intro targetModule
  obtain ⟨c, hc⟩ := local_generator R K O F (nonZeroDivisors R) (nonZeroDivisors O) d b
  rw [← hc]
  exact ⟨c.ne_zero 0, fun ω => ⟨_, c.eq_repr_smul ω⟩⟩

theorem topFormMap_ne_zero_of_bijective_smul_of_isLocalization
    (K A F : Type u) [Field K] [CommRing A] [Algebra K A] [Field F] [Algebra A F] [Algebra K F]
    [IsScalarTower K A F] (M : Submonoid A) [IsLocalization M F]
    (d : ℕ) (b : Module.Basis (Fin d) A (Ω[A⁄K]))
    (ω : ⋀[A]^d (Ω[A⁄K])) (hω : Function.Bijective fun g : A => g • ω) :
    NeronModelInfra.TopFormOrder.topFormMap K K A F d ω ≠ 0 := by
  have : IsLocalizedModule M (KaehlerDifferential.map K K A F) :=
    KaehlerDifferential.isLocalizedModule_map K A F M
  let c := (Stacks.ExteriorPower.topBasis b).ofIsLocalizedModule F M
    (IsLocalization.exteriorPowerMap F (KaehlerDifferential.map K K A F) d)
  obtain ⟨a, ha⟩ := hω.surjective (Stacks.ExteriorPower.topBasis b 0)
  intro hz
  apply c.ne_zero 0
  unfold c
  rw [Module.Basis.ofIsLocalizedModule_apply, Stacks.ExteriorPower.topBasis_apply,
    IsLocalization.exteriorPowerMap_ιMulti, ← topFormMap_ιMulti,
    ← Stacks.ExteriorPower.topBasis_apply b, ← ha]
  let _ := moduleAlong A F (⋀[F]^d (Ω[F⁄K]))
  erw [map_smul, hz, smul_zero]

theorem span_topFormMap_iotaMulti_eq_top_and_exists_units_eq_smul_of_isLocalization_away
    (R K B B' : Type u) [CommRing R] [CommRing K] [Algebra R K] (ϖ : R) [IsLocalization.Away ϖ K]
    [CommRing B] [Algebra R B] [CommRing B'] [Algebra B B'] [Algebra K B'] [Algebra R B']
    [IsScalarTower R B B'] [IsScalarTower R K B'] [IsLocalization.Away (algebraMap R B ϖ) B']
    (d : ℕ) (β : Module.Basis (Fin d) B (Ω[B⁄R])) :
    let _ : Module B (⋀[B']^d (Ω[B'⁄K])) := moduleAlong B B' (⋀[B']^d (Ω[B'⁄K]))
    Submodule.span B' {topFormMap R K B B' d (exteriorPower.ιMulti B d β)} = ⊤ ∧
      ∀ σ : ⋀[B']^d (Ω[B'⁄K]), Submodule.span B' {σ} = ⊤ →
        ∃ u : B'ˣ, σ = (u : B') • topFormMap R K B B' d (exteriorPower.ιMulti B d β) := by
  intro targetModule
  obtain ⟨c, hc⟩ := local_generator R K B B' (Submonoid.powers ϖ)
    (Submonoid.powers (algebraMap R B ϖ)) d β
  rw [← hc]
  refine ⟨(Submodule.span_singleton_eq_top_iff _ _).mpr fun x => ⟨_, (c.eq_repr_smul x).symm⟩,
    fun σ hσ => ?_⟩
  obtain ⟨a, ha⟩ := (Submodule.span_singleton_eq_top_iff B' σ).mp hσ (c 0)
  exact c.exists_unit_of_smul_eq a σ ha

end NeronModelInfra.TopFormOrder
