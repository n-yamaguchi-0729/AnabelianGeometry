/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Divisors.Maps.MapSupport
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear

/-! # Weighted divisors along the two legs of a correspondence -/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

/-- Algebra structure defined by the chosen embedding. -/
abbrev algebraAlong (φ : F →ₐ[K] F') : Algebra F F' := RingHom.toAlgebra φ.toRingHom

theorem isScalarTower_along (φ : F →ₐ[K] F') :
    let : Algebra F F' := algebraAlong φ
    IsScalarTower K F F' := by
  intro induced
  exact IsScalarTower.of_algebraMap_eq (fun x => Eq.symm (φ.commutes x))

theorem isIntegral_along (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) :
    let : Algebra F F' := algebraAlong φ
    Algebra.IsIntegral F F' := by
  intro induced
  exact ⟨hφ⟩

/-- Evaluate a construction using the specified embedding. An additional
leg with the same source and target may supply a different algebra. -/
abbrev alongIntegral {T : Sort*} (f : F →ₐ[K] F') (hf : f.toRingHom.IsIntegral)
    (build : ∀ (_a : Algebra F F') (_tower : IsScalarTower K F F')
      (_integral : Algebra.IsIntegral F F'), T) : T :=
  build (algebraAlong f) (isScalarTower_along f) (isIntegral_along f hf)

variable (K) in
/-- Finiteness relative to this embedding. -/
def FiniteAlong (φ : F →ₐ[K] F') : Prop :=
  let : Algebra F F' := algebraAlong φ
  FiniteDimensional F F'

variable {F₁ : Type*} [Field F₁] [Algebra K F₁] in
variable (K) in
/-- Separability relative to this embedding. -/
def SeparableAlong (φ : F →ₐ[K] F₁) : Prop :=
  let : Algebra F F₁ := algebraAlong φ
  Algebra.IsSeparable F F₁

variable (K) in
/-- Field degree along the chosen embedding. -/
def finrankAlong (φ : F →ₐ[K] F') : ℕ :=
  let : Algebra F F' := algebraAlong φ
  Module.finrank F F'

variable (K) in
/-- Norm formula with the specified algebra structure. -/
def NormFormulaAlong (φ : F →ₐ[K] F') (hfin : FiniteAlong K φ) : Prop :=
  let : Algebra F F' := algebraAlong φ
  have : Module.Finite F F' := hfin
  have : IsScalarTower K F F' := isScalarTower_along φ
  Divisor.PushforwardNormFormula K F F'

variable (K) in
/-- Fundamental identity along the chosen embedding. -/
def FundamentalIdentityAlong (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    [HasPrincipalDivisors K F'] : Prop :=
  alongIntegral φ hφ fun _alg _tower _integral => FundamentalIdentity K F F'

namespace Place

/-- Restrict a place along the specified embedding. -/
def restrictAlong (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (w : Place K F') :
    Place K F :=
  alongIntegral φ hφ fun _alg _tower _integral => w.restrict F

/-- Residue field degree along the chosen embedding. -/
def inertiaDegAlong (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (w : Place K F') : ℕ :=
  alongIntegral φ hφ fun _alg _tower _integral => w.inertiaDeg F

/-- Ramification index along the chosen embedding. -/
def ramificationIndexAlong (φ : F →ₐ[K] F') (w : Place K F') : ℕ :=
  let : Algebra F F' := algebraAlong φ
  w.ramificationIndex F

theorem one_le_ramificationIndexAlong (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (w : Place K F') : 1 ≤ w.ramificationIndexAlong φ := by
  let : Algebra F F' := algebraAlong φ
  have := isIntegral_along φ hφ
  exact Nat.succ_le_of_lt (w.ramificationIndex_pos (F := F))

theorem ord_restrictAlong (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (w : Place K F') (f : F) :
    w.ord (φ f) = Place.ramificationIndexAlong φ w * (w.restrictAlong φ hφ).ord f := by
  let : Algebra F F' := algebraAlong φ
  have := isScalarTower_along φ
  have := isIntegral_along φ hφ
  exact ord_restrict (F := F) w f

variable {F₁ Z : Type*} [Field F₁] [Field Z] [Algebra K F₁] [Algebra K Z]

theorem restrictAlong_congr {φ φ' : F →ₐ[K] F₁} (h : φ = φ')
    (hφ : φ.toRingHom.IsIntegral) (hφ' : φ'.toRingHom.IsIntegral) (w : Place K F₁) :
    w.restrictAlong φ hφ = w.restrictAlong φ' hφ' := by
  cases h
  rfl

variable [HasPrincipalDivisors K Z]

/-- The fibre of a place under the embedding. -/
def fiberAlong (u : F₁ →ₐ[K] Z) (hu : u.toRingHom.IsIntegral) (w₁ : Place K F₁) :
    Finset (Place K Z) :=
  alongIntegral u hu fun _alg _tower _integral => w₁.fiber Z

@[simp]
theorem mem_fiberAlong {u : F₁ →ₐ[K] Z} {hu : u.toRingHom.IsIntegral} {w₁ : Place K F₁}
    {W : Place K Z} : W ∈ fiberAlong u hu w₁ ↔ W.restrictAlong u hu = w₁ := by
  let : Algebra F₁ Z := algebraAlong u
  have := isIntegral_along u hu
  have := isScalarTower_along u
  exact mem_fiber (F := F₁) (F' := Z)

end Place

namespace Divisor

section Pull

variable [HasPrincipalDivisors K F'] (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)

/-- Pull a divisor back along the embedding. -/
def pullbackAlong : Divisor K F →+ Divisor K F' :=
  weightedPull (Place.restrictAlong φ hφ) (Place.ramificationIndexAlong φ)
    (Place.fiberAlong φ hφ) (fun _ _ => Place.mem_fiberAlong)

end Pull

theorem pullbackAlong_apply [HasPrincipalDivisors K F'] (φ : F →ₐ[K] F')
    (hφ : φ.toRingHom.IsIntegral) (D : Divisor K F) (w : Place K F') :
    Divisor.pullbackAlong φ hφ D w
      = Place.ramificationIndexAlong φ w * D (w.restrictAlong φ hφ) := rfl

theorem pullbackAlong_apply_eq_zero [HasPrincipalDivisors K F']
    {φ : F →ₐ[K] F'} {hφ : φ.toRingHom.IsIntegral} {D : Divisor K F} {w : Place K F'}
    (hD : D (w.restrictAlong φ hφ) = 0) :
    Divisor.pullbackAlong φ hφ D w = 0 := by
  simp only [pullbackAlong_apply, hD, mul_zero]

variable {F₁ Z : Type*} [Field F₁] [Field Z] [Algebra K F₁] [Algebra K Z]

theorem pullbackAlong_single [HasPrincipalDivisors K Z] (u : F₁ →ₐ[K] Z)
    (hu : u.toRingHom.IsIntegral) (w₁ : Place K F₁) (n : ℤ) :
    Divisor.pullbackAlong u hu (Finsupp.single w₁ n)
      = ∑ W ∈ Place.fiberAlong u hu w₁,
          Finsupp.single W (n * W.ramificationIndexAlong u) :=
  weightedPull_single (Place.restrictAlong u hu) (Place.ramificationIndexAlong u)
    (Place.fiberAlong u hu) (fun _ _ => Place.mem_fiberAlong) w₁ n

theorem ord_algebraMap_eq_mul_pullbackAlong [HasPrincipalDivisors K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) {m : ℤ} {f : F} {D : Divisor K F}
    (hD : ∀ v : Place K F, v.ord f = m * D v) (w : Place K F') :
    w.ord (φ f) = m * Divisor.pullbackAlong φ hφ D w := by
  simp only [Place.ord_restrictAlong φ hφ, pullbackAlong_apply, hD, mul_left_comm]

section Pull

variable [HasPrincipalDivisors K F'] (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)

theorem isPrincipal_pullbackAlong {D : Divisor K F} (hD : D.IsPrincipal) :
    (pullbackAlong φ hφ D).IsPrincipal := by
  obtain ⟨x, hx, dx⟩ := hD
  refine ⟨φ x, (map_ne_zero_iff φ φ.injective).mpr hx, fun w => ?_⟩
  rw [pullbackAlong_apply, dx, Place.ord_restrictAlong φ hφ]

theorem degree_pullbackAlong (hFI : FundamentalIdentityAlong K φ hφ) (D : Divisor K F) :
    degree (pullbackAlong φ hφ D) = (finrankAlong K φ : ℤ) * degree D := by
  let : Algebra F F' := algebraAlong φ
  have := isScalarTower_along φ
  have := isIntegral_along φ hφ
  have : FundamentalIdentity K F F' := hFI
  exact degree_pullback (F' := F') D

theorem pullbackAlong_mem_degZero (hFI : FundamentalIdentityAlong K φ hφ) {D : Divisor K F}
    (hD : D ∈ degZero (K := K) (F := F)) :
    pullbackAlong φ hφ D ∈ degZero (K := K) (F := F') :=
  mem_degZero.mpr ((degree_pullbackAlong φ hφ hFI D).trans
    (by rw [mem_degZero.mp hD, mul_zero]))

end Pull

section Push

variable (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)

/-- Push a divisor forward along the embedding. -/
def pushforwardAlong : Divisor K F' →+ Divisor K F :=
  collectPoints (Place.restrictAlong φ hφ) (fun w => w.inertiaDegAlong φ hφ)

@[simp]
theorem degree_pushforwardAlong (D : Divisor K F') :
    degree (pushforwardAlong φ hφ D) = degree D := by
  let : Algebra F F' := algebraAlong φ
  have := isScalarTower_along φ
  have := isIntegral_along φ hφ
  exact degree_pushforward (F := F) D

theorem pushforwardAlong_mem_degZero {D : Divisor K F'}
    (hD : D ∈ degZero (K := K) (F := F')) :
    pushforwardAlong φ hφ D ∈ degZero (K := K) (F := F) :=
  mem_degZero.mpr ((degree_pushforwardAlong φ hφ D).trans (mem_degZero.mp hD))

theorem isPrincipal_pushforwardAlong (hfin : FiniteAlong K φ)
    (hN : NormFormulaAlong K φ hfin) {D : Divisor K F'} (hD : D.IsPrincipal) :
    (pushforwardAlong φ hφ D).IsPrincipal := by
  let : Algebra F F' := algebraAlong φ
  have := isScalarTower_along φ
  have : Module.Finite F F' := hfin
  obtain ⟨f, hf, values⟩ := hD
  exact ⟨Algebra.norm F f, Algebra.norm_ne_zero_iff.mpr hf, hN f hf D values⟩

end Push

theorem pushforwardAlong_single (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (w : Place K F') (n : ℤ) :
    Divisor.pushforwardAlong φ hφ (Finsupp.single w n)
      = Finsupp.single (w.restrictAlong φ hφ) (n * w.inertiaDegAlong φ hφ) := by
  rw [pushforwardAlong, collectPoints, Finsupp.liftAddHom_apply_single, mul_comm n]
  rfl

theorem support_pushforwardAlong_subset [DecidableEq (Place K F)]
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (D : Divisor K F') :
    (Divisor.pushforwardAlong φ hφ D).support ⊆ D.support.image (Place.restrictAlong φ hφ) := by
  let : Algebra F F' := algebraAlong φ
  have := isIntegral_along φ hφ
  have := isScalarTower_along φ
  exact support_pushforward_subset (F := F) D

theorem ord_norm_eq_mul_pushforwardAlong
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hfin : FiniteAlong K φ)
    (hN : NormFormulaAlong K φ hfin) {m : ℤ} {f : F'} {D : Divisor K F'} (hf : f ≠ 0)
    (hD : ∀ w : Place K F', w.ord f = m * D w) (v : Place K F) :
    (let _ : Algebra F F' := algebraAlong φ; v.ord (Algebra.norm F f)) =
      m * Divisor.pushforwardAlong φ hφ D v := by
  let : Algebra F F' := algebraAlong φ
  have := isScalarTower_along φ
  have : Module.Finite F F' := hfin
  have multiple : ∀ w : Place K F', (m • D) w = w.ord f :=
    fun w => by rw [show (m • D) w = m • D w from rfl, hD, smul_eq_mul]
  calc
    _ = pushforwardAlong φ hφ (m • D) v := (hN f hf _ multiple v).symm
    _ = _ := by
      rw [map_zsmul]
      exact smul_eq_mul m _

end Divisor

section Span

variable [HasPrincipalDivisors K F'] (φ ψ : F →ₐ[K] F')
  (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)

namespace Divisor

/-- Pull back along the first leg and push forward along the second. -/
def correspondence : Divisor K F →+ Divisor K F :=
  AddMonoidHom.comp (pushforwardAlong ψ hψ) (pullbackAlong φ hφ)

theorem correspondence_apply (D : Divisor K F) :
    correspondence φ ψ hφ hψ D = pushforwardAlong ψ hψ (pullbackAlong φ hφ D) := rfl

theorem degree_correspondence (hFI : FundamentalIdentityAlong K φ hφ) (D : Divisor K F) :
    Divisor.degree (correspondence φ ψ hφ hψ D) = (finrankAlong K φ : ℤ) * Divisor.degree D :=
  (degree_pushforwardAlong ψ hψ _).trans (degree_pullbackAlong φ hφ hFI D)

theorem correspondence_mem_degZero (hFI : FundamentalIdentityAlong K φ hφ) {D : Divisor K F}
    (hD : D ∈ degZero (K := K) (F := F)) :
    correspondence φ ψ hφ hψ D ∈ degZero (K := K) (F := F) := by
  apply mem_degZero.mpr
  rw [degree_correspondence φ ψ hφ hψ hFI, mem_degZero.mp hD, mul_zero]

theorem correspondence_mem_principal (hfin : FiniteAlong K ψ)
    (hN : NormFormulaAlong K ψ hfin) {D : Divisor K F}
    (hD : D ∈ principal (K := K) (F := F)) :
    correspondence φ ψ hφ hψ D ∈ principal (K := K) (F := F) := by
  apply mem_principal.mpr
  apply isPrincipal_pushforwardAlong ψ hψ hfin hN
  exact isPrincipal_pullbackAlong φ hφ (mem_principal.mp hD)

end Divisor

namespace Pic0

variable (hFI : FundamentalIdentityAlong K φ hφ)
variable (hfin : FiniteAlong K ψ) (hN : NormFormulaAlong K ψ hfin)

/-- Restrict the correspondence to degree-zero divisors. -/
def degZeroCorrespondence :
    Divisor.degZero (K := K) (F := F) →+ Divisor.degZero (K := K) (F := F) :=
  onDegreeKernels (Divisor.correspondence φ ψ hφ hψ)
    (fun {_} => Divisor.correspondence_mem_degZero φ ψ hφ hψ hFI)

@[simp]
theorem coe_degZeroCorrespondence (D : Divisor.degZero (K := K) (F := F)) :
    (degZeroCorrespondence φ ψ hφ hψ hFI D : Divisor K F) =
      Divisor.correspondence φ ψ hφ hψ (D : Divisor K F) := rfl

/-- The induced correspondence on degree-zero divisor classes. -/
def correspondence : Pic0 K F →+ Pic0 K F :=
  descendDegreeMap (degZeroCorrespondence φ ψ hφ hψ hFI) fun _ h =>
    Divisor.correspondence_mem_principal φ ψ hφ hψ hfin hN h

theorem correspondence_mk (D : Divisor.degZero (K := K) (F := F)) :
    correspondence φ ψ hφ hψ hFI hfin hN (mk D) =
      mk (degZeroCorrespondence φ ψ hφ hψ hFI D) := rfl

end Pic0

end Span

namespace SemilinearAut

/-- Compatibility of semilinear automorphisms with a ring homomorphism. -/
def IntertwinesAlong (ι : F →+* F') (g : SemilinearAut K F) (g' : SemilinearAut K F') : Prop :=
  ∀ x, g' • ι x = ι (g • x)

theorem IntertwinesAlong.inv {ι : F →+* F'} {g : SemilinearAut K F} {g' : SemilinearAut K F'}
    (h : IntertwinesAlong ι g g') : IntertwinesAlong ι g⁻¹ g'⁻¹ := by
  intro x
  apply MulAction.injective g'
  dsimp only
  rw [smul_inv_smul, h (g⁻¹ • x), smul_inv_smul]

theorem IntertwinesAlong.one (ι : F →+* F') :
    IntertwinesAlong ι (1 : SemilinearAut K F) (1 : SemilinearAut K F') :=
  fun x => (one_smul _ _).trans (congrArg ι (one_smul _ x).symm)

theorem IntertwinesAlong.mul {ι : F →+* F'} {g₁ g₂ : SemilinearAut K F}
    {g₁' g₂' : SemilinearAut K F'} (h₁ : IntertwinesAlong ι g₁ g₁')
    (h₂ : IntertwinesAlong ι g₂ g₂') : IntertwinesAlong ι (g₁ * g₂) (g₁' * g₂') := by
  intro x
  simp only [mul_smul, h₂ x, h₁ (g₂ • x)]

end SemilinearAut

end AlgebraicCurve
