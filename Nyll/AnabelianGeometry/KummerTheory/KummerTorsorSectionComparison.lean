/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.KummerTheory.SectionKummerComparison
public import Nyll.EtaleFundamentalGroups.Cohomology.SemilinearTorsorDescent

/-! # Kummer comparison from the original two cusp fibers

The reference decomposition subgroup fixes the two chosen fiber points. At a
second cusp, its actual decomposition action and literal root coordinates give
the root-quotient equations. The comparison therefore uses the original torsor
actions, rather than adding those cohomology equations as assumptions.
This is the algebraic comparison step; geometric character and cusp transport
are supplied separately by the retained arithmetic cover.
-/

@[expose] public section
noncomputable section

open _root_.KummerTheory groupCohomology EtaleFundamentalGroups.Cohomology

namespace AnabelianGeometry.KummerTheory

universe u v w

@[instance_reducible]
private def sectionRootsAction
    (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (m : ℕ) :
    MulDistribMulAction Gal(Ω/K) (rootsOfUnity m Ω) where
  smul σ ζ := restrictRootsOfUnity σ.toRingHom m ζ
  one_smul ζ := by apply Subtype.ext; apply Units.ext; rfl
  mul_smul σ τ ζ := by apply Subtype.ext; apply Units.ext; rfl
  smul_one σ := (restrictRootsOfUnity σ.toRingHom m).map_one
  smul_mul σ ζ ε := (restrictRootsOfUnity σ.toRingHom m).map_mul ζ ε

/-- Literal root coordinates turn the actual cusp action on one fiber into
its original Kummer root quotient. -/
theorem rootQuotient_of_torsor_coordinate
    {K Ω : Type} {P : Type u} {X : Type v} [Field K] [Field Ω] [Algebra K Ω] [Group P]
    (m : ℕ) [Torsor (rootsOfUnity m Ω) X] [MulAction P X]
    (π : P →* Gal(Ω/K)) (S : X → Ωˣ)
    (hscale : ∀ (ζ : rootsOfUnity m Ω) x, S (ζ • x) = ζ.val * S x)
    (x : X) (g : P) (haction : S (g • x) = π g • S x) :
    rootQuotient (S x) (π g) = ((g • x) /ₛ x : rootsOfUnity m Ω).val := by
  change (π g • S x) / S x = _
  calc
    (π g • S x) / S x = S (g • x) / S x := congrArg (fun z : Ωˣ => z / S x) haction.symm
    _ = (((g • x) /ₛ x : rootsOfUnity m Ω).val * S x) / S x :=
      congrArg (fun z : Ωˣ => z / S x)
        ((congrArg S (sdiv_smul (g • x) x).symm).trans (hscale _ x))
    _ = ((g • x) /ₛ x : rootsOfUnity m Ω).val := mul_div_cancel_right _ _

/-- A literal nonzero root coordinate separates the points of its original torsor. -/
theorem torsor_root_coordinate_injective
    {Ω : Type} {X : Type v} [Field Ω] (m : ℕ) [Torsor (rootsOfUnity m Ω) X]
    (S : X → Ωˣ)
    (hscale : ∀ (ζ : rootsOfUnity m Ω) x, S (ζ • x) = ζ.val * S x) :
    Function.Injective S := by
  intro x y hxy
  have h := hscale (x /ₛ y) y
  rw [sdiv_smul, hxy] at h
  have hval : ((x /ₛ y : rootsOfUnity m Ω).val) = 1 := mul_eq_right.mp h.symm
  have hroot : (x /ₛ y : rootsOfUnity m Ω) = 1 := Subtype.ext hval
  have hpoint := sdiv_smul x y
  rw [hroot, one_smul] at hpoint
  exact hpoint.symm

/-- At a reference cusp with value one, the original root fiber supplies a
normalized point fixed by its entire decomposition subgroup. -/
theorem exists_fixed_point_of_unit_root_coordinate
    {K Ω : Type} {P : Type u} {X : Type v} [Field K] [Field Ω] [Algebra K Ω] [Group P]
    (m : ℕ) [Torsor (rootsOfUnity m Ω) X] [MulAction P X]
    (π : P →* Gal(Ω/K)) (D : Subgroup P) (S : X → Ωˣ)
    (hpow : ∀ x, S x ^ m = 1)
    (hscale : ∀ (ζ : rootsOfUnity m Ω) x, S (ζ • x) = ζ.val * S x)
    (haction : ∀ (g : D) x, S (g.val • x) = π g.val • S x) :
    ∃ x₀ : X, S x₀ = 1 ∧ ∀ g : D, g.val • x₀ = x₀ := by
  let x : X := Classical.choice inferInstance
  let ζ : rootsOfUnity m Ω := ⟨(S x)⁻¹, (mem_rootsOfUnity m _).mpr (by
    rw [inv_pow, hpow, inv_one])⟩
  have hone : S (ζ • x) = 1 := (hscale ζ x).trans (inv_mul_cancel (S x))
  refine ⟨ζ • x, hone, ?_⟩
  intro g
  apply torsor_root_coordinate_injective m S hscale
  rw [haction, hone, smul_one]

/-- Compare actual root torsors at two rational cusps. The reference cusp
normalizes the arithmetic cocycle, and the second cusp supplies the actual
finite Kummer classes with the prescribed geometric exponent. -/
theorem finitePowerClass_eq_pow_of_cusp_torsors
    {K Ω : Type} {P : Type u} {X : Type v} {Y : Type w}
    [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [Group P] (m e : ℕ)
    [Torsor (rootsOfUnity m Ω) X] [Torsor (rootsOfUnity m Ω) Y]
    [MulAction P X] [MulAction P Y]
    (π : P →* Gal(Ω/K))
    (hX : ∀ (g : P) (ζ : rootsOfUnity m Ω) (x : X),
      g • (ζ • x) = restrictRootsOfUnity (π g).toRingHom m ζ • (g • x))
    (hY : ∀ (g : P) (ζ : rootsOfUnity m Ω) (y : Y),
      g • (ζ • y) = restrictRootsOfUnity (π g).toRingHom m ζ • (g • y))
    (x₀ : X) (y₀ : Y)
    (hgeom : ∀ g : P, π g = 1 →
      ((g • y₀) /ₛ y₀ : rootsOfUnity m Ω).val =
        ((g • x₀) /ₛ x₀ : rootsOfUnity m Ω).val ^ e)
    (D₀ : Subgroup P) (hD₀ : Function.Surjective (fun g : D₀ => π g.val))
    (hfixX : ∀ g : D₀, g.val • x₀ = x₀)
    (hfixY : ∀ g : D₀, g.val • y₀ = y₀)
    (D : Subgroup P) (hD : Function.Surjective (fun g : D => π g.val))
    (c : P) (hc : π c = 1)
    (a b : Kˣ) (S : X → Ωˣ) (T : Y → Ωˣ)
    (hSpow : ∀ x, S x ^ m = Units.map (algebraMap K Ω).toMonoidHom b)
    (hTpow : ∀ y, T y ^ m = Units.map (algebraMap K Ω).toMonoidHom a)
    (hSscale : ∀ (ζ : rootsOfUnity m Ω) x, S (ζ • x) = ζ.val * S x)
    (hTscale : ∀ (ζ : rootsOfUnity m Ω) y, T (ζ • y) = ζ.val * T y)
    (hSaction : ∀ (g : D) x, S (g.val • x) = π g.val • S x)
    (hTaction : ∀ (g : D) y, T ((c * g.val * c⁻¹) • y) = π g.val • T y) :
    finitePowerClass m a = finitePowerClass m b ^ e := by
  let := sectionRootsAction K Ω m
  let f : P → Ωˣ := fun g => ((g • y₀) /ₛ y₀ : rootsOfUnity m Ω).val
  let g : P → Ωˣ := fun g => ((g • x₀) /ₛ x₀ : rootsOfUnity m Ω).val
  have hf : @IsMulCocycle₁ P Ωˣ _ _ (MulAction.compHom Ωˣ π).toSMul f := by
    intro x y
    exact congrArg Subtype.val (semilinearDisplacement_mul π hY y₀ x y)
  have hg : @IsMulCocycle₁ P Ωˣ _ _ (MulAction.compHom Ωˣ π).toSMul g := by
    intro x y
    exact congrArg Subtype.val (semilinearDisplacement_mul π hX x₀ x y)
  let s₀ : Gal(Ω/K) → P := fun σ => (hD₀ σ).choose.val
  have hs₀ (σ : Gal(Ω/K)) : π (s₀ σ) = σ := (hD₀ σ).choose_spec
  have hsec (σ : Gal(Ω/K)) : f (s₀ σ) = g (s₀ σ) ^ e := by
    change (((hD₀ σ).choose.val • y₀) /ₛ y₀ : rootsOfUnity m Ω).val =
      (((hD₀ σ).choose.val • x₀) /ₛ x₀ : rootsOfUnity m Ω).val ^ e
    rw [hfixX, hfixY, sdiv_self, sdiv_self, Subgroup.coe_one, one_pow]
  let s : Gal(Ω/K) → P := fun σ => (hD σ).choose.val
  have hs (σ : Gal(Ω/K)) : π (s σ) = σ := (hD σ).choose_spec
  apply finitePowerClass_eq_pow_of_normalized_section_comparison π m e a b
    (T y₀) (S x₀) (hTpow y₀) (hSpow x₀) f g hf hg
    (fun x => (mem_rootsOfUnity m (f x)).mp
      (((x • y₀) /ₛ y₀ : rootsOfUnity m Ω).property))
    s₀ hs₀ hgeom hsec s hs c hc
  · intro σ
    have H := rootQuotient_of_torsor_coordinate m π S hSscale x₀
      (s σ) (hSaction ((hD σ).choose) x₀)
    exact (congrArg (rootQuotient (S x₀)) (hs σ)).symm.trans H
  · intro σ
    have hlabel : π (c * s σ * c⁻¹) = σ := by
      rw [map_mul, map_mul, map_inv, hc, one_mul, inv_one, mul_one, hs]
    have hact : T ((c * s σ * c⁻¹) • y₀) = π (c * s σ * c⁻¹) • T y₀ :=
      (hTaction ((hD σ).choose) y₀).trans
        (congrArg (fun τ : Gal(Ω/K) => τ • T y₀) ((hs σ).trans hlabel.symm))
    have H := rootQuotient_of_torsor_coordinate m π T hTscale y₀
      (c * s σ * c⁻¹) hact
    exact (congrArg (rootQuotient (T y₀)) hlabel).symm.trans H

end AnabelianGeometry.KummerTheory
