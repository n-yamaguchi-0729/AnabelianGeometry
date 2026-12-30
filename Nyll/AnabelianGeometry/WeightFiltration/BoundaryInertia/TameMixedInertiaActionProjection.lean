module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.ProCGroups.Abelian.SigmaCoverImage

/-! # Transport of geometric Galois action to the native tame quotient -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.Abelian

namespace EtaleFundamentalGroups.Tame

open ProCGroups.Abelian.MixedAbelianProSigma

/-- Conjugation on the actual tame geometric abelian pro-Σ quotient is
the image of the original geometric abelian Galois action. The equality
uses the same arithmetic lift and retains its label. -/
theorem tameAbelianProSigmaProjection_intertwines_arithmetic
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosure k K] [IsSepClosure k K]
    {C U : Scheme} [IsIntegral C] [IsIntegral U] [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ C) [IsOpenImmersion j]
    [ConnectedSpace (pullback (Spec.algebraMap k K) (j ≫ c) : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) (j ≫ c)) (sigma : Set ℕ) :
    let p := pullback.snd (Spec.algebraMap k K) (j ≫ c)
    let z := xi ≫ p
    let π := arithmeticFundamentalGroupHom k K (j ≫ c) z
    let πt := tameArithmeticProjection k K c j z
    let D := πt.toMonoidHom.ker
    let : CompactSpace D :=
      (ContinuousMonoidHom.isClosed_ker πt).isClosedEmbedding_subtypeVal.compactSpace
    let q := (AbelianProSigmaQuotient.mk sigma D).comp
      (geometricTameArithmeticProjection k K c j xi)
    let a := TopologicalAbelianization.lift q
    ∀ (g : π₁ᵉᵗ(z)) (v : TopologicalAbelianization (π₁ᵉᵗ(xi))),
      a (geometricAbelianGaloisAction k K U (j ≫ c) xi (π g) v) =
        abelianConjugation sigma D (tameProjection c j z g) (a v) := by
  intro p z π πt D compactD q a g v
  obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk (π₁ᵉᵗ(xi)) v
  let e := geometricFundamentalGroupKernelEquiv k K U (j ≫ c) xi
  let y := e.symm (MulAut.conjNormal g (e x))
  have hy : fundamentalGroupHom p xi y = g * fundamentalGroupHom p xi x * g⁻¹ :=
    congrArg Subtype.val (e.apply_symm_apply (MulAut.conjNormal g (e x)))
  have ha := congrArg a
    (geometricAbelianGaloisAction_mk_of_conjugate k K U (j ≫ c) xi g x y hy)
  refine ha.trans ?_
  let d := geometricTameArithmeticProjection k K c j xi
  change AbelianProSigmaQuotient.mk sigma D (d y) =
    AbelianProSigmaQuotient.mk sigma D (MulAut.conjNormal (tameProjection c j z g) (d x))
  apply congrArg (AbelianProSigmaQuotient.mk sigma D)
  apply Subtype.ext
  change tameProjection c j z (fundamentalGroupHom p xi y) =
    tameProjection c j z g * tameProjection c j z (fundamentalGroupHom p xi x) *
      (tameProjection c j z g)⁻¹
  rw [hy, map_mul, map_mul, map_inv]

end EtaleFundamentalGroups.Tame
