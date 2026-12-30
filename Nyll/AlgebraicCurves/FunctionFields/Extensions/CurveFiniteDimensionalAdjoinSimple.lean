/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
public import Mathlib.RingTheory.Unramified.Finite

/-!
# Finiteness over a transcendental coordinate
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.FunctionFields.Proofs
namespace IsCurveOver_finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType

open AlgebraicCurve IntermediateField

namespace R1AF8KappaFinChild

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem subsingleton_kaehler_adjoin (x : F)
    (hspan : Submodule.span F {KaehlerDifferential.D K F x} = ⊤) :
    Subsingleton Ω[F⁄K⟮x⟯] := by
  let L := KaehlerDifferential.map K K⟮x⟯ F F
  have kernel : (⊤ : Submodule F Ω[F⁄K]) ≤ LinearMap.ker L := by
    rw [← hspan, Submodule.span_le, Set.singleton_subset_iff]
    change L (KaehlerDifferential.D K F x) = 0
    unfold L
    rw [KaehlerDifferential.map_D]
    let t : K⟮x⟯ := ⟨x, mem_adjoin_simple_self K x⟩
    change KaehlerDifferential.D K⟮x⟯ F (algebraMap K⟮x⟯ F t) = 0
    rw [Derivation.map_algebraMap]
  have vanish (η : Ω[F⁄K⟮x⟯]) : η = 0 := by
    obtain ⟨ω, rfl⟩ := KaehlerDifferential.map_surjective K K⟮x⟯ F η
    exact LinearMap.mem_ker.mp (kernel (Submodule.mem_top : ω ∈ ⊤))
  exact ⟨fun η θ => (vanish η).trans (vanish θ).symm⟩

private theorem nonzero_exact [IsCurveOver K F] :
    ∃ x : F, KaehlerDifferential.D K F x ≠ 0 := by
  obtain ⟨η, nz⟩ := exists_ne (0 : Ω[F⁄K])
  by_contra! zero
  apply nz
  clear nz
  have mem : η ∈ Submodule.span F (Set.range (KaehlerDifferential.D K F)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  induction mem using Submodule.span_induction with
  | mem ω h =>
    obtain ⟨x, rfl⟩ := h
    exact zero x
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, zero_add]
  | smul a x _ hx => rw [hx, smul_zero]

theorem exists_finiteDimensional_adjoin [IsCurveOver K F] [Algebra.EssFiniteType K F] :
    ∃ x : F, FiniteDimensional K⟮x⟯ F := by
  obtain ⟨x, hx⟩ := nonzero_exact (K := K) (F := F)
  have rank : Module.finrank F Ω[F⁄K] = 1 := IsCurveOver.finrank_kaehler
  have : Module.Finite F Ω[F⁄K] := Module.finite_of_finrank_eq_succ rank
  have full : Submodule.span F {KaehlerDifferential.D K F x} = ⊤ :=
    by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hx, rank]
  have : Algebra.FormallyUnramified K⟮x⟯ F := ⟨subsingleton_kaehler_adjoin x full⟩
  have : Algebra.EssFiniteType K⟮x⟯ F := Algebra.EssFiniteType.of_comp K K⟮x⟯ F
  exact ⟨x, Algebra.FormallyUnramified.finite_of_free (R := K⟮x⟯) (S := F)⟩

end R1AF8KappaFinChild

end IsCurveOver_finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType
end AlgebraicCurves.FunctionFields.Proofs

namespace AlgebraicCurve.IsCurveOver

open _root_.AlgebraicCurves.FunctionFields.Proofs in
open IsCurveOver_finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType in
open AlgebraicCurve IntermediateField in
theorem finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    {t : F} (ht : Transcendental K t) :
    FiniteDimensional K⟮t⟯ F := by
  rcases R1AF8KappaFinChild.exists_finiteDimensional_adjoin (K := K) (F := F) with ⟨x, h⟩
  have : FiniteDimensional K⟮x⟯ F := h
  exact finiteDimensional_adjoin_of_transcendental x ht

end AlgebraicCurve.IsCurveOver
end ProofImplementation
