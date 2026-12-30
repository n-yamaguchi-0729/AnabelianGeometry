/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions

/-! # Divisor filtration, its quotient and the dual action of rational functions -/

@[expose] public noncomputable section

open WithZero Module

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The Riemann–Roch space of a divisor. -/
abbrev LSpace (D : Divisor K F) := riemannRochSpace D
/-- Dimension of the Riemann–Roch space. -/
abbrev ell (D : Divisor K F) := Module.finrank K (LSpace D)

variable {D E : Divisor K F}

theorem mem_lSpace_iff {f : F} :
    f ∈ LSpace D ↔ ∀ v : Place K F, v.adicValuation f ≤ WithZero.exp (D v) := Iff.rfl

theorem mem_lSpace_iff_ord {f : F} :
    f ∈ LSpace D ↔ f = 0 ∨ ∀ v : Place K F, -D v ≤ v.ord f := by
  rw [mem_riemannRochSpace_iff]
  by_cases e : f = 0
  · exact iff_of_true (fun _ => Or.inl e) (Or.inl e)
  · simp only [e, false_or]

theorem lSpace_mono (hDE : D ≤ E) : LSpace D ≤ LSpace E :=
  Submodule.comap_mono (adeleBdd_mono hDE)

theorem algebraMap_mem_lSpace_zero (c : K) :
    algebraMap K F c ∈ LSpace (0 : Divisor K F) := by
  intro v
  exact (v.adicValuation_algebraMap_le_one c).trans_eq exp_zero.symm

theorem one_mem_lSpace_zero : (1 : F) ∈ LSpace (0 : Divisor K F) :=
  fun v => (map_one v.adicValuation).trans_le (le_of_eq exp_zero.symm)

/-- Every everywhere-regular function comes from the base field. -/
def ConstantsAreBase (K F : Type*) [Field K] [Field F] [Algebra K F] : Prop :=
  LSpace (0 : Divisor K F) = LinearMap.range (Algebra.linearMap K F)

theorem ell_zero_eq_one_of_constantsAreBase (h : ConstantsAreBase K F) :
    ell (0 : Divisor K F) = 1 := by
  unfold ConstantsAreBase at h
  let e := LinearEquiv.ofInjective (Algebra.linearMap K F) (algebraMap K F).injective
  exact ((e.trans (LinearEquiv.ofEq _ _ h.symm)).finrank_eq.symm).trans (Module.finrank_self K)

theorem diagonalHom_injective [Nonempty (Place K F)] :
    Function.Injective (diagonalHom K F) :=
  fun _ _ h => congrFun h (Classical.arbitrary _)

theorem diagonal_mem_adeleBdd_iff {f : F} :
    diagonalHom K F f ∈ adeleBdd D ↔ f ∈ LSpace D := Iff.rfl

theorem diagonal_mem_globalSub (f : F) : diagonalHom K F f ∈ globalSub K F := ⟨f, rfl⟩

theorem map_diagonal_lSpace (D : Divisor K F) :
    (LSpace D).map (diagonalHom K F) = adeleBdd D ⊓ globalSub K F :=
  (Submodule.map_comap_eq (diagonalHom K F) (adeleBdd D)).trans (inf_comm _ _)

/-- Identify bounded functions with bounded diagonal adeles. -/
def lSpaceEquivAdeleBddInfGlobal [Nonempty (Place K F)] (D : Divisor K F) :
    LSpace D ≃ₗ[K] (adeleBdd D ⊓ globalSub K F : Submodule K (Place K F → F)) :=
  let f := (diagonalHom K F).comp (LSpace D).subtype
  let e := LinearEquiv.ofInjective f (diagonalHom_injective.comp (LSpace D).injective_subtype)
  e.trans (LinearEquiv.ofEq _ _ (by unfold f; rw [LinearMap.range_comp,
    Submodule.range_subtype, map_diagonal_lSpace]))

theorem finrank_adeleBdd_inf_global_eq_ell [Nonempty (Place K F)] (D : Divisor K F) :
    Module.finrank K (adeleBdd D ⊓ globalSub K F : Submodule K (Place K F → F)) = ell D :=
  (lSpaceEquivAdeleBddInfGlobal D).symm.finrank_eq

variable (K F) in
/-- The space of adeles over the ground field. -/
def adeleSpace : Submodule K (Place K F → F) := ⨆ D : Divisor K F, adeleBdd D

theorem adeleBdd_le_adeleSpace : adeleBdd D ≤ adeleSpace K F := le_iSup _ D

theorem adeleBdd_directed :
    Directed (· ≤ ·) (adeleBdd (K := K) (F := F)) :=
  fun P Q => ⟨P ⊔ Q, adeleBdd_mono le_sup_left, adeleBdd_mono le_sup_right⟩

theorem mem_adeleSpace_iff {α : Place K F → F} :
    α ∈ adeleSpace K F ↔ ∃ D : Divisor K F, α ∈ adeleBdd D :=
  Submodule.mem_iSup_of_directed _ adeleBdd_directed

private theorem principalBound {f : F} {P : Divisor K F} (hP : ∀ v, P v = v.ord f) :
    f ∈ LSpace (-P) :=
  mem_lSpace_iff_ord.mpr (Or.inr fun v => by rw [neg_apply, neg_neg, hP])

theorem diagonal_mem_adeleSpace [HasPrincipalDivisors K F] (f : F) :
    diagonalHom K F f ∈ adeleSpace K F := by
  apply mem_adeleSpace_iff.mpr
  by_cases hf : f = 0
  · exact ⟨0, by rw [hf, map_zero]; exact zero_mem _⟩
  obtain ⟨P, val, _⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf
  exact ⟨-P, principalBound val⟩

variable (K F) in
/-- The sum of bounded adeles and principal adeles. -/
abbrev adeleBddPrincipal (D : Divisor K F) : Submodule K (adeleSpace K F) :=
  (adeleBdd D).comap (adeleSpace K F).subtype ⊔ (globalSub K F).comap (adeleSpace K F).subtype

/-- Dimension of the quotient by bounded and principal adeles. -/
def indexOfSpecialty (D : Divisor K F) :=
  Module.finrank K (adeleSpace K F ⧸ adeleBddPrincipal K F D)

theorem indexOfSpecialty_eq (D : Divisor K F) :
    indexOfSpecialty D = Module.finrank K (adeleSpace K F ⧸ adeleBddPrincipal K F D) := rfl

/-- Functionals vanishing on bounded and principal adeles. -/
def omegaSpace (D : Divisor K F) := (adeleBddPrincipal K F D).dualAnnihilator

theorem omegaSpace_vanishBdd {D : Divisor K F} {φ : Module.Dual K (adeleSpace K F)}
    (hφ : φ ∈ omegaSpace D) {α : adeleSpace K F} (hα : (α : Place K F → F) ∈ adeleBdd D) :
    φ α = 0 :=
  (Submodule.mem_dualAnnihilator φ).mp hφ α (Submodule.mem_sup_left hα)

theorem omegaSpace_vanishGlobal {D : Divisor K F} {φ : Module.Dual K (adeleSpace K F)}
    (hφ : φ ∈ omegaSpace D) {α : adeleSpace K F} (hα : (α : Place K F → F) ∈ globalSub K F) :
    φ α = 0 :=
  (Submodule.mem_dualAnnihilator φ).mp hφ α (Submodule.mem_sup_right hα)

theorem omegaSpace_antitone {D E : Divisor K F} (hDE : D ≤ E) :
    omegaSpace E ≤ omegaSpace D :=
  Submodule.dualAnnihilator_anti (sup_le_sup (Submodule.comap_mono (adeleBdd_mono hDE)) le_rfl)

/-- Identify the annihilator with the dual of the quotient. -/
def omegaSpaceEquivIndexDual (D : Divisor K F) :
    omegaSpace D ≃ₗ[K] Module.Dual K (adeleSpace K F ⧸ adeleBddPrincipal K F D) :=
  (Submodule.dualQuotEquivDualAnnihilator _).symm

theorem finrank_omegaSpace_eq_indexOfSpecialty (D : Divisor K F) :
    Module.finrank K (omegaSpace D) = indexOfSpecialty D := by
  exact (omegaSpaceEquivIndexDual D).finrank_eq.trans (by rw [indexOfSpecialty_eq,
    Subspace.dual_finrank_eq])

variable (K F) in
/-- The union of the spaces of bounded Weil differentials. -/
def weilDifferentialModule : Submodule K (Module.Dual K (adeleSpace K F)) := ⨆ D, omegaSpace D

theorem omegaSpace_le_weilDifferentialModule (D : Divisor K F) :
    omegaSpace D ≤ weilDifferentialModule K F := le_iSup _ D

theorem omegaSpace_directed :
    Directed (· ≤ ·) (omegaSpace (K := K) (F := F)) :=
  fun P Q => ⟨P ⊓ Q, omegaSpace_antitone inf_le_left, omegaSpace_antitone inf_le_right⟩

theorem mem_weilDifferentialModule_iff {φ : Module.Dual K (adeleSpace K F)} :
    φ ∈ weilDifferentialModule K F ↔ ∃ D : Divisor K F, φ ∈ omegaSpace D :=
  Submodule.mem_iSup_of_directed _ omegaSpace_directed

variable (K) in
/-- Pointwise multiplication by a global function. -/
def mulAdele (f : F) : (Place K F → F) →ₗ[K] (Place K F → F) :=
  LinearMap.mulLeft K (diagonalHom K F f)

@[simp] theorem mulAdele_apply (f : F) (α : Place K F → F) (v : Place K F) :
    mulAdele K f α v = f * α v := rfl

@[simp] theorem mulAdele_one : mulAdele K (1 : F) = LinearMap.id :=
  LinearMap.ext fun x => one_mul x

theorem mulAdele_mul (f g : F) :
    mulAdele K (f * g) = (mulAdele K f).comp (mulAdele K g) :=
  LinearMap.ext fun x => mul_assoc (diagonalHom K F f) (diagonalHom K F g) x

theorem mulAdele_mem_adeleBdd_add {f : F} {a : Place K F → F}
    (hf : f ∈ LSpace E) (ha : a ∈ adeleBdd D) : mulAdele K f a ∈ adeleBdd (E + D) := by
  intro v
  rw [mulAdele_apply, map_mul, add_apply, exp_add]
  exact mul_le_mul' (hf v) (ha v)

theorem mulAdele_mem_adeleBdd_sub {f : F} (_hf : f ≠ 0) {P : Divisor K F}
    (hP : ∀ v, P v = v.ord f) {D : Divisor K F} {α : Place K F → F}
    (hα : α ∈ adeleBdd D) : mulAdele K f α ∈ adeleBdd (D - P) := by
  rw [sub_eq_add_neg, add_comm]
  exact mulAdele_mem_adeleBdd_add (principalBound hP) hα

theorem mulAdele_globalSub_le (f : F) :
    (globalSub K F).map (mulAdele K f) ≤ globalSub K F := by
  apply Submodule.map_le_iff_le_comap.mpr
  rintro _ ⟨g, rfl⟩
  exact diagonal_mem_globalSub (f * g)

theorem mulAdele_mem_adeleSpace [HasPrincipalDivisors K F] (f : F) {α : Place K F → F}
    (hα : α ∈ adeleSpace K F) : mulAdele K f α ∈ adeleSpace K F := by
  obtain ⟨E, he⟩ := mem_adeleSpace_iff.mp (diagonal_mem_adeleSpace (K := K) f)
  obtain ⟨D, hd⟩ := mem_adeleSpace_iff.mp hα
  exact adeleBdd_le_adeleSpace (mulAdele_mem_adeleBdd_add (diagonal_mem_adeleBdd_iff.mp he) hd)

variable (K F) in
/-- Multiplication by a global function on the adele space. -/
def adeleSpaceMul [HasPrincipalDivisors K F] (f : F) : adeleSpace K F →ₗ[K] adeleSpace K F :=
  (mulAdele K f).restrict fun _ => mulAdele_mem_adeleSpace f

@[simp] theorem adeleSpaceMul_coe [HasPrincipalDivisors K F] (f : F) (α : adeleSpace K F) :
    (adeleSpaceMul K F f α : Place K F → F) = mulAdele K f (α : Place K F → F) := rfl

variable (K F) in
/-- The induced action on adelic functionals. -/
def weilSmul [HasPrincipalDivisors K F] (f : F) :
    Module.Dual K (adeleSpace K F) →ₗ[K] Module.Dual K (adeleSpace K F) :=
  (adeleSpaceMul K F f).dualMap

@[simp] theorem weilSmul_apply [HasPrincipalDivisors K F] (f : F)
    (φ : Module.Dual K (adeleSpace K F)) (α : adeleSpace K F) :
    weilSmul K F f φ α = φ (adeleSpaceMul K F f α) := rfl

theorem adeleSpaceMul_one [HasPrincipalDivisors K F] :
    adeleSpaceMul K F (1 : F) = LinearMap.id :=
  LinearMap.ext fun a => Subtype.ext (LinearMap.congr_fun (mulAdele_one (K := K) (F := F)) a.val)

theorem adeleSpaceMul_mul [HasPrincipalDivisors K F] (f g : F) :
    adeleSpaceMul K F (f * g) = (adeleSpaceMul K F f).comp (adeleSpaceMul K F g) :=
  LinearMap.ext fun a => Subtype.ext (LinearMap.congr_fun (mulAdele_mul (K := K) f g) a.val)

@[simp] theorem weilSmul_one [HasPrincipalDivisors K F] :
    weilSmul K F (1 : F) = LinearMap.id :=
  LinearMap.ext fun φ => LinearMap.ext fun a => congrArg φ (LinearMap.congr_fun adeleSpaceMul_one a)

theorem weilSmul_mul [HasPrincipalDivisors K F] (f g : F) :
    weilSmul K F (f * g) = (weilSmul K F g).comp (weilSmul K F f) :=
  LinearMap.ext fun φ => LinearMap.ext fun a =>
    congrArg φ (LinearMap.congr_fun (adeleSpaceMul_mul f g) a)

theorem weilSmul_injective [HasPrincipalDivisors K F] {f : F} (hf : f ≠ 0) :
    Function.Injective (weilSmul K F f) := by
  have inv : (weilSmul K F f⁻¹).comp (weilSmul K F f) = LinearMap.id :=
    (weilSmul_mul (K := K) f f⁻¹).symm.trans (by rw [mul_inv_cancel₀ hf, weilSmul_one])
  exact Function.LeftInverse.injective (g := weilSmul K F f⁻¹) (LinearMap.congr_fun inv)

theorem weilSmul_mem_omegaSpace_of_mem_lSpace [HasPrincipalDivisors K F]
    {W D : Divisor K F} {φ : Module.Dual K (adeleSpace K F)} (hφ : φ ∈ omegaSpace W)
    {g : F} (hg : g ∈ LSpace (W - D)) :
    weilSmul K F g φ ∈ omegaSpace D := by
  have incl : adeleBddPrincipal K F D ≤ (adeleBddPrincipal K F W).comap (adeleSpaceMul K F g) := by
    apply sup_le
    · intro a ha
      rw [Submodule.mem_comap]
      apply Submodule.mem_sup_left
      have b := mulAdele_mem_adeleBdd_add hg (D := D) (a := a.val) ha
      rwa [sub_add_cancel] at b
    · intro a ha
      rw [Submodule.mem_comap]
      exact Submodule.mem_sup_right (mulAdele_globalSub_le (K := K) g ⟨a.val, ha, rfl⟩)
  exact (Submodule.mem_dualAnnihilator _).mpr fun a ha =>
    (Submodule.mem_dualAnnihilator _).mp hφ _ (incl ha)

theorem weilSmul_mem_omegaSpace_add [HasPrincipalDivisors K F] {f : F} (_hf : f ≠ 0)
    {P : Divisor K F} (hP : ∀ v, P v = v.ord f) {D : Divisor K F}
    {φ : Module.Dual K (adeleSpace K F)} (hφ : φ ∈ omegaSpace D) :
    weilSmul K F f φ ∈ omegaSpace (D + P) := by
  apply weilSmul_mem_omegaSpace_of_mem_lSpace hφ
  rw [show D - (D + P) = -P by abel]
  exact principalBound hP

variable (K F) in
/-- The linear orbit map of a differential. -/
def differentialOrbit [HasPrincipalDivisors K F] (φ : Module.Dual K (adeleSpace K F)) :
    F →ₗ[K] Module.Dual K (adeleSpace K F) where
  toFun x := weilSmul K F x φ
  map_add' x y := LinearMap.ext fun a =>
    (congrArg φ (show adeleSpaceMul K F (x+y) a =
      adeleSpaceMul K F x a + adeleSpaceMul K F y a from
      Subtype.ext (funext fun v => add_mul x y (a.val v)))).trans (map_add φ _ _)
  map_smul' c x := LinearMap.ext fun a =>
    (congrArg φ (show adeleSpaceMul K F (c • x) a = c • adeleSpaceMul K F x a from
      Subtype.ext (funext fun v => smul_mul_assoc c x (a.val v)))).trans (map_smul φ c _)

variable (K F) in
/-- Pairing with the translates of a differential. -/
def residuePairing [HasPrincipalDivisors K F] (W D : Divisor K F)
    {φ : Module.Dual K (adeleSpace K F)} (hφ : φ ∈ omegaSpace W) :
    LSpace (W - D) →ₗ[K] omegaSpace D :=
  (differentialOrbit K F φ).restrict fun _ => weilSmul_mem_omegaSpace_of_mem_lSpace hφ

@[simp] theorem residuePairing_apply_coe [HasPrincipalDivisors K F] (W D : Divisor K F)
    {φ : Module.Dual K (adeleSpace K F)} (hφ : φ ∈ omegaSpace W) (g : LSpace (W - D)) :
    (residuePairing K F W D hφ g : Module.Dual K (adeleSpace K F))
      = weilSmul K F (g : F) φ := rfl

theorem residuePairing_injective [HasPrincipalDivisors K F] (W D : Divisor K F)
    {φ : Module.Dual K (adeleSpace K F)} (hφ : φ ∈ omegaSpace W) (hφ0 : φ ≠ 0) :
    Function.Injective (residuePairing K F W D hφ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  by_contra nz
  apply hφ0
  exact weilSmul_injective (K := K) (f := x.val) nz
    ((congrArg Subtype.val hx).trans (map_zero (weilSmul K F x.val)).symm)

theorem ell_sub_le_indexOfSpecialty [HasPrincipalDivisors K F] (W D : Divisor K F)
    {φ : Module.Dual K (adeleSpace K F)} (hφ : φ ∈ omegaSpace W) (hφ0 : φ ≠ 0)
    [Module.Finite K (omegaSpace (K := K) (F := F) D)] :
    ell (W - D) ≤ indexOfSpecialty D :=
  (LinearMap.finrank_le_finrank_of_injective (residuePairing_injective W D hφ hφ0)).trans_eq
    (finrank_omegaSpace_eq_indexOfSpecialty D)

variable (K F)

/-- Every nonzero Weil differential gives unique coordinates on the module. -/
def WeilDifferentialRankOne [HasPrincipalDivisors K F] : Prop :=
  ∀ {φ : Module.Dual K (adeleSpace K F)}, φ ∈ weilDifferentialModule K F → φ ≠ 0 →
    ∀ {μ : Module.Dual K (adeleSpace K F)}, μ ∈ weilDifferentialModule K F →
      ∃! f : F, μ = weilSmul K F f φ

/-- Every nonzero Weil differential has a largest bounding divisor. -/
def HasWeilCanonicalDivisor : Prop :=
  ∀ {φ : Module.Dual K (adeleSpace K F)}, φ ∈ weilDifferentialModule K F → φ ≠ 0 →
    ∃ W : Divisor K F, φ ∈ omegaSpace W ∧ ∀ D : Divisor K F, φ ∈ omegaSpace D → D ≤ W

variable {K F}

/-- Attainment of the maximum of degree minus dimension. -/
structure RiemannGenusReachedAt (γ : ℤ) (D₀ : Divisor K F) : Prop where
  /-- The maximizing Riemann–Roch space is finite dimensional. -/
  finite : FiniteDimensional K (LSpace D₀)
  /-- The divisor attains genus minus one. -/
  eq : Divisor.degree D₀ - (ell D₀ : ℤ) = γ - 1
  /-- Every divisor satisfies the same upper bound. -/
  isMax : ∀ D : Divisor K F, Divisor.degree D - (ell D : ℤ) ≤ γ - 1

variable (K F)

/-- The prescribed genus is attained by some divisor. -/
def RiemannGenusReached (γ : ℤ) : Prop :=
  Nonempty (Place K F) ∧ FiniteDimensional K (LSpace (0 : Divisor K F)) ∧
    ∃ D₀ : Divisor K F, RiemannGenusReachedAt γ D₀

/-- Existence of the genus via the maximum over divisors. -/
def StichtenothGenusExists : Prop :=
  Nonempty (Place K F) ∧ FiniteDimensional K (LSpace (0 : Divisor K F)) ∧
    ∃ γ : ℤ, ∃ D₀ : Divisor K F, RiemannGenusReachedAt γ D₀

/-- Uniform boundedness of degree minus dimension. -/
def RiemannGenusBounded : Prop :=
  ∃ γ : ℤ, ∀ D : Divisor K F, Divisor.degree D - (ell D : ℤ) ≤ γ

/-- Some divisor has finite-dimensional adelic quotient. -/
def IndexOfSpecialtyFinite : Prop :=
  ∃ D : Divisor K F, Module.Finite K (adeleSpace K F ⧸ adeleBddPrincipal K F D)

end AlgebraicCurve
