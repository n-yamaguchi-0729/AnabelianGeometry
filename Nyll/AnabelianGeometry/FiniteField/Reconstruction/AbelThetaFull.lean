/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelFullComparison
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPointFibreCount
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSchemeRealization
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaTransverseExample

/-! # Fullness and transversality agree for the cyclic theta correspondence -/

public section

universe u

open AlgebraicGeometry.PointFibre

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  {m : ℕ} {W : Divisor K F}

/-- Fullness can be read from the tangent test at every point of the fiber.
The reference transverse fiber and a smooth proper geometric model exist
for the given curve and multiplier. -/
theorem full_iff_transverse (p : Place K F) (hw : IsCanonicalClass W)
    (hg : 2 ≤ genusFF K F) (hm : m ≠ 0) (hz : (m : K) = 0)
    (A : Fin 3 → Divisor K F) (C : Cells (3 * genusFF K F) → Divisor K F) :
    Full m A C ↔ TransverseFiber m W A C := by
  obtain ⟨B, D, ht⟩ := exists_transverseFiber_example p hw hg hm
  obtain ⟨P⟩ := exists_abelSchemePresentation p hw (by omega) (3 * genusFF K F) m
  refine P.full_iff_transverse_of_point_bound hz hw ht ?_ A C
  intro y₀ hn₀ hf₀ hk y hn hf
  exact card_compare P.s P.t P.f (Fintype.card (Rows (3 * genusFF K F)) * genusFF K F)
    P.hf y₀ hn₀ hf₀ hk y hn hf

end AlgebraicCurve.Divisor.ThetaCycle
