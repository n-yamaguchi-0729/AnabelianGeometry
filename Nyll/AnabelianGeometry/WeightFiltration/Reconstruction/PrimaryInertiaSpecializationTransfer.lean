/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.AbelianProPModule
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.TameCharacteristicPrimaryTorsion
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RepresentationTheory.Coinvariants

/-! # Characteristic-primary specialization on torsion-free inertia coinvariants -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.WeightFiltration

universe u v w x g

variable (p : ℕ) [Fact p.Prime]
  {I : Type g} [Monoid I]
  {A : Type u} {B : Type v} {C : Type w} {D : Type x}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [Module ℤ_[p] A] [Module ℤ_[p] B] [Module ℤ_[p] C] [Module ℤ_[p] D]

/-- Over the p-adic integers, absence of p-torsion gives torsion-freeness. -/
theorem padic_isTorsionFree_of_prime_nsmul
    (h : ∀ a : B, p • a = 0 → a = 0) : Module.IsTorsionFree ℤ_[p] B := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r a ha
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  rw [PadicInt.unitCoeff_spec hr, mul_smul] at ha
  have hann := (PadicInt.unitCoeff hr).isUnit.smul_eq_zero.mp ha
  generalize r.valuation = n at hann
  induction n with
  | zero => simpa only [pow_zero, one_smul] using hann
  | succ n ih =>
      apply ih
      apply h
      rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← mul_smul, ← pow_succ']
      exact hann

open AlgebraicGeometry AlgebraicCurve CategoryTheory EtaleFundamentalGroups.Tame
  ProCGroups.Abelian in
/-- The actual abelian pro-p target on the characteristic-p tame curve
is torsion-free as a module over the p-adic integers. -/
theorem tame_abelianProP_padic_isTorsionFree
    {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (M : CurveModel k F) {X : Scheme} [IsIntegral X] [IsNormalIntegral X]
    [IsLocallyNoetherian X] (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j]
    [QuasiSeparated j] [CharP k p] :
    Module.IsTorsionFree ℤ_[p] (Additive (AbelianProPQuotient p
      (π₁ᵗ(M.toBase, j, X.genericExtensionMorphism (SeparableClosure X.functionField))))) := by
  apply padic_isTorsionFree_of_prime_nsmul p
  intro a ha
  exact Additive.toMul.injective (tame_curve_abelianProP_eq_one_of_pow_prime M j p a.toMul
    (congrArg Additive.toMul ha))

variable (ρ : Representation ℤ_[p] I A)

/-- Quotient first by inertia differences, then by the torsion in the
coinvariants. -/
def inertiaTorsionFreeProjection :
    A →ₗ[ℤ_[p]] (ρ.Coinvariants ⧸ Submodule.torsion ℤ_[p] ρ.Coinvariants) :=
  (Submodule.mkQ _).comp (Representation.Coinvariants.mk ρ)

theorem inertiaTorsionFreeProjection_surjective :
    Function.Surjective (inertiaTorsionFreeProjection p ρ) :=
  (Submodule.mkQ_surjective _).comp (Representation.Coinvariants.mk_surjective ρ)

/-- Invariant integral functionals detect precisely the torsion-free inertia
quotient when the original p-adic module is finite. -/
theorem ker_le_inertiaTorsionFreeProjection_of_dual [Module.Finite ℤ_[p] A]
    (a : A →ₗ[ℤ_[p]] C)
    (h : ∀ F : A →ₗ[ℤ_[p]] ℤ_[p], (∀ i, F.comp (ρ i) = F) →
      LinearMap.ker a ≤ LinearMap.ker F) :
    LinearMap.ker a ≤ LinearMap.ker (inertiaTorsionFreeProjection p ρ) := by
  let V := ρ.Coinvariants ⧸ Submodule.torsion ℤ_[p] ρ.Coinvariants
  let q : A →ₗ[ℤ_[p]] V := inertiaTorsionFreeProjection p ρ
  let : Module.Finite ℤ_[p] V :=
    Module.Finite.of_surjective q (inertiaTorsionFreeProjection_surjective p ρ)
  let : Module.Free ℤ_[p] V := Module.free_of_finite_type_torsion_free'
  let basis := Module.Free.chooseBasis ℤ_[p] V
  intro x hx
  apply LinearMap.mem_ker.mpr
  apply basis.forall_coord_eq_zero_iff.mp
  intro j
  let F := (basis.coord j).comp q
  have hF (i : I) : F.comp (ρ i) = F := by
    apply LinearMap.ext
    intro y
    exact congrArg
      (fun z => basis.coord j (Submodule.mkQ (Submodule.torsion ℤ_[p] ρ.Coinvariants) z))
      (Representation.Coinvariants.mk_self_apply ρ i y)
  exact LinearMap.mem_ker.mp ((h F hF) hx)

/-- An inertia-invariant map with torsion-free target induces an actual
map from the torsion-free coinvariants. -/
def inertiaTorsionFreeDescent [Module.IsTorsionFree ℤ_[p] B]
    (s : A →ₗ[ℤ_[p]] B) (hs : ∀ i, s.comp (ρ i) = s) :
    (ρ.Coinvariants ⧸ Submodule.torsion ℤ_[p] ρ.Coinvariants) →ₗ[ℤ_[p]] B :=
  Submodule.liftQ _ (Representation.Coinvariants.lift ρ s hs) (by
    intro y hy
    obtain ⟨a, ha⟩ := hy
    change (a : ℤ_[p]) • y = 0 at ha
    apply (smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero a)).mp
    rw [← map_smul, ha, map_zero])

@[simp]
theorem inertiaTorsionFreeDescent_projection [Module.IsTorsionFree ℤ_[p] B]
    (s : A →ₗ[ℤ_[p]] B) (hs : ∀ i, s.comp (ρ i) = s) (a : A) :
    inertiaTorsionFreeDescent p ρ s hs (inertiaTorsionFreeProjection p ρ a) = s a := rfl

/-- In a commuting specialization square, a surjective generic comparison
and a bijective reduction on torsion-free coinvariants determine the
characteristic-primary curve specialization. The closed comparison becomes
bijective as a conclusion. -/
theorem inertiaTorsionFreeDescent_bijective_of_comparison
    (σ : Representation ℤ_[p] I C)
    [Module.IsTorsionFree ℤ_[p] B] [Module.IsTorsionFree ℤ_[p] D]
    (s : A →ₗ[ℤ_[p]] B) (hs : ∀ i, s.comp (ρ i) = s)
    (t : C →ₗ[ℤ_[p]] D) (ht : ∀ i, t.comp (σ i) = t)
    (a : A →ₗ[ℤ_[p]] C) (ha : ∀ i, a.comp (ρ i) = (σ i).comp a)
    (b : B →ₗ[ℤ_[p]] D) (hcomm : b.comp s = t.comp a)
    (ha_surj : Function.Surjective a) (hs_surj : Function.Surjective s)
    (hker : LinearMap.ker a ≤ LinearMap.ker (inertiaTorsionFreeProjection p ρ))
    (ht_bij : Function.Bijective (inertiaTorsionFreeDescent p σ t ht)) :
    Function.Bijective (inertiaTorsionFreeDescent p ρ s hs) ∧ Function.Bijective b := by
  let qA := inertiaTorsionFreeProjection p ρ
  let qC := inertiaTorsionFreeProjection p σ
  let target := ρ.Coinvariants ⧸ Submodule.torsion ℤ_[p] ρ.Coinvariants
  let d : C →ₗ[ℤ_[p]] target := a.liftOfSurjective ha_surj ⟨qA, hker⟩
  have hd (z : A) : d (a z) = qA z := LinearMap.equivOfSurjective_apply ha_surj hker
  have hd_inv (i : I) : d.comp (σ i) = d := by
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := ha_surj z
    change d (σ i (a w)) = d (a w)
    have hw : a (ρ i w) = σ i (a w) := LinearMap.congr_fun (ha i) w
    rw [← hw, hd, hd]
    exact congrArg (Submodule.mkQ (Submodule.torsion ℤ_[p] ρ.Coinvariants))
      (Representation.Coinvariants.mk_self_apply ρ i w)
  let e : (σ.Coinvariants ⧸ Submodule.torsion ℤ_[p] σ.Coinvariants) →ₗ[ℤ_[p]] target :=
    inertiaTorsionFreeDescent p σ d hd_inv
  have he (z : A) : e (qC (a z)) = qA z := by
    change inertiaTorsionFreeDescent p σ d hd_inv (inertiaTorsionFreeProjection p σ (a z)) = _
    rw [inertiaTorsionFreeDescent_projection, hd]
  have he_surj : Function.Surjective e := by
    intro y
    obtain ⟨z, rfl⟩ := inertiaTorsionFreeProjection_surjective p ρ y
    exact ⟨qC (a z), he z⟩
  let s₀ := inertiaTorsionFreeDescent p ρ s hs
  have hs₀_surj : Function.Surjective s₀ := by
    intro y
    obtain ⟨z, rfl⟩ := hs_surj y
    exact ⟨qA z, inertiaTorsionFreeDescent_projection p ρ s hs z⟩
  have htriangle : b.comp (s₀.comp e) = inertiaTorsionFreeDescent p σ t ht := by
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := inertiaTorsionFreeProjection_surjective p σ y
    obtain ⟨w, rfl⟩ := ha_surj z
    change b (s₀ (e (qC (a w)))) = inertiaTorsionFreeDescent p σ t ht (qC (a w))
    rw [he]
    exact LinearMap.congr_fun hcomm w
  have htriangle_fun : b ∘ s₀ ∘ e = inertiaTorsionFreeDescent p σ t ht :=
    funext fun y => LinearMap.congr_fun htriangle y
  have hchain : Function.Bijective (b ∘ s₀ ∘ e) := htriangle_fun.symm ▸ ht_bij
  refine ⟨⟨?_, hs₀_surj⟩, ⟨?_, ?_⟩⟩
  · intro x y hxy
    obtain ⟨v, rfl⟩ := he_surj x
    obtain ⟨w, rfl⟩ := he_surj y
    exact congrArg e (hchain.1 (congrArg b hxy))
  · intro x y hxy
    obtain ⟨v, rfl⟩ := hs₀_surj x
    obtain ⟨w, rfl⟩ := hs₀_surj y
    obtain ⟨z, rfl⟩ := he_surj v
    obtain ⟨z', rfl⟩ := he_surj w
    exact congrArg (s₀ ∘ e) (hchain.1 hxy)
  · intro y
    obtain ⟨z, hz⟩ := hchain.2 y
    exact ⟨s₀ (e z), hz⟩

end AnabelianGeometry.WeightFiltration
