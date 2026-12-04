/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointOrbits
public import Nyll.AnabelianGeometry.FiniteField.DecompositionLiftSeparation
public import Nyll.ProCGroups.Abelian.FirstQuotientGeometricKernel

/-!
# The separation reduction on actual first-cover normalization points

The constructed point action and same-base-point transitivity give a
displacement in the original first quotient. Arithmetic surjectivity of
the actual point stabilizer corrects it to a geometric displacement. The
existing no-fixed-class argument then proves equality of these actual
points when their actual decomposition stabilizers agree.

This is an integration reduction. The native Frobenius fixed-vanishing
supplier and the rational-point arithmetic surjectivity supplier remain
explicit inputs; no final separatedness theorem is claimed here. At a
nonrational closed point, the geometric-orbit map in
`FirstCoverNormalizationPoints` supplies the appropriate geometric
displacement without asserting this arithmetic surjectivity.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.FiniteField

universe u v w

private theorem exists_kernel_displacement
    {P : Type u} {Γ : Type v} {T : Type w}
    [Group P] [Group Γ] [MulAction P T]
    (r : P →* Γ) (x : T) (p : P)
    (h : Function.Surjective (r.comp (MulAction.stabilizer P x).subtype)) :
    ∃ a : r.ker, (a : P) • x = p • x := by
  obtain ⟨d, hd⟩ := h (r p)
  refine ⟨⟨p * (d : P)⁻¹, ?_⟩, ?_⟩
  · change r (p * (d : P)⁻¹) = 1
    change r (d : P) = r p at hd
    rw [map_mul, map_inv, hd, mul_inv_cancel]
  · change (p * (d : P)⁻¹) • x = p • x
    rw [mul_smul]
    exact congrArg (fun t : T => p • t)
      ((MulAction.stabilizer P x).inv_mem d.property)

variable {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  [IsNormalIntegral X] [IsNormalIntegral U]
  (j : U ⟶ X) [IsOpenImmersion j] (Ω : Type u) [Field Ω]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker]

/-- Native fixed vanishing and arithmetic lifting reduce actual first-cover
point separation to the already constructed original stabilizer action.
The inertia quotient is the unrestricted geometric intersection, so this
reduction retains wild inertia. -/
theorem firstCoverNormalizationPoint_eq_of_no_fixed
    (x y : FirstCoverNormalizationPoint j Ω π)
    (hbase : firstCoverNormalizationBase j Ω π x = firstCoverNormalizationBase j Ω π y)
    (harith : Function.Surjective ((arithmeticFirstProjection π).toMonoidHom.comp
      (MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker) x).subtype))
    (d : MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker) x)
    (hfixed : ∀ a : (arithmeticFirstProjection π).toMonoidHom.ker ⧸
      (MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker) x).subgroupOf
        (arithmeticFirstProjection π).toMonoidHom.ker,
      decompositionInertiaQuotientConj (arithmeticFirstProjection π).toMonoidHom.ker
        (MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker) x) d a = a → a = 1)
    (hD : MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker) y =
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker) x) : y = x := by
  obtain ⟨p, hp⟩ := firstCoverNormalizationPoint_exists_smul_of_base_eq j Ω π x y hbase
  obtain ⟨a, ha⟩ := exists_kernel_displacement (arithmeticFirstProjection π).toMonoidHom
    x p harith
  have hay : (a : ArithmeticFirstQuotient π.toMonoidHom.ker) • x = y := ha.trans hp
  have hst : MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
      ((a : ArithmeticFirstQuotient π.toMonoidHom.ker) • x) =
        MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker) x := by
    rw [hay]
    exact hD
  exact hay.symm.trans (smul_eq_of_stabilizer_eq_of_no_fixed
    (arithmeticFirstProjection π).toMonoidHom.ker x a d hfixed hst)

end AnabelianGeometry.FiniteField
