/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Kummer.Concrete.RootCharacters
public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Kummer comparison by a normalized arithmetic section

Two finite root cocycles agreeing on geometric elements and on a fixed
section agree on the arithmetic group. A change of geometric lift at
a second section changes its root cocycle by a roots-of-unity coboundary.
-/

@[expose] public section

open _root_.KummerTheory groupCohomology

namespace AnabelianGeometry.KummerTheory

section Cocycles

variable {P Γ A : Type*} [Group P] [Group Γ] [CommGroup A] [MulAction Γ A]

/-- Agreement on the geometric kernel and a section determines the whole
crossed cocycle. The section is used only as a choice of lifts. -/
theorem mulCocycle_eq_of_agreeOnKernel_and_section
    (π : P →* Γ) (f g : P → A)
    (hf : @IsMulCocycle₁ P A _ _ (MulAction.compHom A π).toSMul f)
    (hg : @IsMulCocycle₁ P A _ _ (MulAction.compHom A π).toSMul g)
    (s : Γ → P) (hs : ∀ γ, π (s γ) = γ)
    (hker : ∀ x, π x = 1 → f x = g x)
    (hsec : ∀ γ, f (s γ) = g (s γ)) : f = g := by
  funext x
  let k := x * (s (π x))⁻¹
  have hπ : π k = 1 := by
    change π (x * (s (π x))⁻¹) = 1
    rw [map_mul, map_inv, hs, mul_inv_cancel]
  have hk : k * s (π x) = x := by
    change (x * (s (π x))⁻¹) * s (π x) = x
    rw [mul_assoc, inv_mul_cancel, mul_one]
  calc
    f x = f (k * s (π x)) := congrArg f hk.symm
    _ = π k • f (s (π x)) * f k := hf k (s (π x))
    _ = π k • g (s (π x)) * g k := by rw [hsec, hker k hπ]
    _ = g (k * s (π x)) := (hg k (s (π x))).symm
    _ = g x := congrArg g hk

/-- Geometric conjugation changes the value on a lift by the coboundary
of the inverse cocycle value of the conjugating element. -/
theorem mulCocycle_conj_div_of_mem_kernel
    (π : P →* Γ) (f : P → A)
    (hf : @IsMulCocycle₁ P A _ _ (MulAction.compHom A π).toSMul f)
    (c : P) (hc : π c = 1) (x : P) :
    f (c * x * c⁻¹) / f x = (π x • (f c)⁻¹) / (f c)⁻¹ := by
  let _ : MulAction P A := MulAction.compHom A π
  have hinv := map_inv_of_isMulCocycle₁ hf c
  change π c • f c⁻¹ = (f c)⁻¹ at hinv
  rw [hc, one_smul] at hinv
  have hcx : f (c * x) = f x * f c := by
    have h : f (c * x) = π c • f x * f c := hf c x
    rw [hc, one_smul] at h
    exact h
  calc
    f (c * x * c⁻¹) / f x = (π (c * x) • f c⁻¹ * f (c * x)) / f x :=
      congrArg (fun y : A => y / f x) (hf (c * x) c⁻¹)
    _ = ((π x • (f c)⁻¹) * f x * f c) / f x := by
      rw [map_mul, hc, one_mul, hinv, hcx, mul_assoc]
    _ = ((π x • (f c)⁻¹) * f c * f x) / f x := by
      rw [mul_right_comm (π x • (f c)⁻¹) (f x) (f c)]
    _ = (π x • (f c)⁻¹) / (f c)⁻¹ := by
      rw [mul_div_cancel_right, div_eq_mul_inv, inv_inv]

end Cocycles

/-- The normalized arithmetic root torsors produce a concrete Kummer
coboundary upon comparison at a second section. -/
theorem rootQuotients_cohomologous_of_normalized_section_comparison
    {K Ω P : Type*} [Field K] [Field Ω] [Algebra K Ω] [Group P]
    (π : P →* Gal(Ω/K)) (m : ℕ) (r t : Ωˣ) (f g : P → Ωˣ)
    (hf : @IsMulCocycle₁ P Ωˣ _ _ (MulAction.compHom Ωˣ π).toSMul f)
    (hg : @IsMulCocycle₁ P Ωˣ _ _ (MulAction.compHom Ωˣ π).toSMul g)
    (hfroot : ∀ x, f x ^ m = 1)
    (s₀ : Gal(Ω/K) → P) (hs₀ : ∀ σ, π (s₀ σ) = σ)
    (hker : ∀ x, π x = 1 → f x = g x)
    (hsec : ∀ σ, f (s₀ σ) = g (s₀ σ))
    (s : Gal(Ω/K) → P) (hs : ∀ σ, π (s σ) = σ)
    (c : P) (hc : π c = 1)
    (ht : ∀ σ, rootQuotient t σ = g (s σ))
    (hr : ∀ σ, rootQuotient r σ = f (c * s σ * c⁻¹)) :
    ∃ ζ : Ωˣ, ζ ^ m = 1 ∧
      ∀ σ : Gal(Ω/K), rootQuotient r σ / rootQuotient t σ = rootQuotient ζ σ := by
  have heq := mulCocycle_eq_of_agreeOnKernel_and_section π f g hf hg s₀ hs₀ hker hsec
  refine ⟨(f c)⁻¹, ?_, ?_⟩
  · rw [inv_pow, hfroot, inv_one]
  · intro σ
    have htc : rootQuotient t σ = f (s σ) := (ht σ).trans (congrFun heq (s σ)).symm
    calc
      rootQuotient r σ / rootQuotient t σ = f (c * s σ * c⁻¹) / f (s σ) :=
        congrArg₂ (· / ·) (hr σ) htc
      _ = (π (s σ) • (f c)⁻¹) / (f c)⁻¹ :=
        mulCocycle_conj_div_of_mem_kernel π f hf c hc (s σ)
      _ = rootQuotient ((f c)⁻¹) σ := by
        change (π (s σ) • (f c)⁻¹) / (f c)⁻¹ = (σ • (f c)⁻¹) / (f c)⁻¹
        rw [hs]

end AnabelianGeometry.KummerTheory
