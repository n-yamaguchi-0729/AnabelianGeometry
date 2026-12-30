/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.KummerTheory.KummerSectionComparison
public import Nyll.AnabelianGeometry.KummerTheory.KummerRecovery

/-!
# Finite Kummer classes from normalized arithmetic sections

The arithmetic section at the reference cusp fixes the geometric character comparison.
Geometric conjugation at another cusp supplies a genuine root coboundary. Descent then
yields the finite power-class identity used by the coordinate-recovery theorem, without
assuming a cohomology comparison.
-/

@[expose] public section

open _root_.KummerTheory groupCohomology

namespace AnabelianGeometry.KummerTheory

/-- A normalized arithmetic section comparison, with a specified power on geometric
characters, gives the corresponding equality of actual finite Kummer classes. -/
theorem finitePowerClass_eq_pow_of_normalized_section_comparison
    {K Ω P : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [Group P]
    (π : P →* Gal(Ω/K)) (m e : ℕ) (a b : Kˣ) (r t : Ωˣ)
    (hrpow : r ^ m = Units.map (algebraMap K Ω).toMonoidHom a)
    (htpow : t ^ m = Units.map (algebraMap K Ω).toMonoidHom b)
    (f g : P → Ωˣ)
    (hf : @IsMulCocycle₁ P Ωˣ _ _ (MulAction.compHom Ωˣ π).toSMul f)
    (hg : @IsMulCocycle₁ P Ωˣ _ _ (MulAction.compHom Ωˣ π).toSMul g)
    (hfroot : ∀ x, f x ^ m = 1)
    (s₀ : Gal(Ω/K) → P) (hs₀ : ∀ σ, π (s₀ σ) = σ)
    (hker : ∀ x, π x = 1 → f x = g x ^ e)
    (hsec : ∀ σ, f (s₀ σ) = g (s₀ σ) ^ e)
    (s : Gal(Ω/K) → P) (hs : ∀ σ, π (s σ) = σ)
    (c : P) (hc : π c = 1)
    (ht : ∀ σ, rootQuotient t σ = g (s σ))
    (hr : ∀ σ, rootQuotient r σ = f (c * s σ * c⁻¹)) :
    finitePowerClass m a = finitePowerClass m b ^ e := by
  have hgp : @IsMulCocycle₁ P Ωˣ _ _ (MulAction.compHom Ωˣ π).toSMul
      (fun x => g x ^ e) := by
    intro x y
    change g (x * y) ^ e = (π x • g y ^ e) * g x ^ e
    have hxy : g (x * y) = (π x • g y) * g x := hg x y
    rw [hxy, mul_pow, smul_pow']
  have htp (σ : Gal(Ω/K)) : rootQuotient (t ^ e) σ = g (s σ) ^ e := by
    change (σ • t ^ e) / t ^ e = g (s σ) ^ e
    rw [smul_pow', ← div_pow]
    exact congrArg (fun z : Ωˣ => z ^ e) (ht σ)
  obtain ⟨ζ, hζ, hcompare⟩ := rootQuotients_cohomologous_of_normalized_section_comparison
    π m r (t ^ e) f (fun x => g x ^ e) hf hgp hfroot s₀ hs₀ hker hsec s hs c hc htp hr
  have hte : (t ^ e) ^ m = Units.map (algebraMap K Ω).toMonoidHom (b ^ e) := by
    rw [pow_right_comm, htpow, map_pow]
  exact (finitePowerClass_eq_of_cohomologous_rootQuotients m a (b ^ e)
    r (t ^ e) ζ hrpow hte hζ hcompare).trans ((finitePowerClass m).map_pow b e)

end AnabelianGeometry.KummerTheory
