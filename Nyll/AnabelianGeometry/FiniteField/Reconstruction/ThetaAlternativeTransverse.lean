/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGaussTransport
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaPackComparison

/-! # Transversality at a competing solution of the theta equations -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {k m : ℕ}
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  {X : Fin 3 → Divisor K F} {P Q : Fin 3 → Place K F} {W : Divisor K F}
  {t : BlockCoordinates k → Place K F} {Y : BlockCells k → Place K F}

private theorem main_transverse_of_representatives (p : Place K F) (hw : IsCanonicalClass W)
    {A B : Fin 3 → Divisor K F} (Q : Fin 3 → Place K F)
    (hb : ∀ j, B j ∈ completeLinearSystem (A j))
    (hr : ∀ j, ReducedStar (B j)) (hn : ¬ IsCriticalCycle W B Q) :
    (∀ j, ReducedStar (A j)) ∧ ¬ IsCriticalCycle W A Q := by
  have ha (j) := (reducedStar_iff_of_principal (hb j).2).mp (hr j)
  refine ⟨ha, ?_⟩
  rintro ⟨α, hα, hdet⟩
  refine hn ⟨α, fun j => ?_, hdet⟩
  obtain ⟨E, he, hg⟩ := (hα j).incidence p hw (ha j).1
  have heq := ((ell_eq_one_iff_unique_representative p _).mp (ha j).1.2).unique he (hb j)
  subst E
  exact isGaussSection_of_le (hα j).1 (mem_own_completeLinearSystem (hb j).1) hg.2.2.2

/-- A single regular comparison suffices for the main rows. For each
auxiliary cell choose another comparison keeping that entire cell visible. -/
theorem alternative_transverse (hk : k + 2 = genusFF K F) (hw : IsCanonicalClass W)
    (ht : RegularSource P t) (hs : (Q, Y) ∈ support m (mainOutput m X P t) (cellOutput P t))
    {i : Fin 3} (hi : P i ≠ Q i)
    (hregular : ∀ (i b : Fin 3) (o : Omission k) u,
      Comparison m X P i b o u t → RegularComparison W i b o u) :
    Transverse m W (mainOutput m X P t) (cellOutput P t) Q Y := by
  obtain ⟨b, o, u, hc, hq, he, -, -⟩ :=
    exists_comparison hk ht hs hi (blockCell i 0 0 (0 : Fin (k + 2)))
  obtain ⟨hx, hn, -⟩ := hregular i b o u hc
  rw [hq] at hn
  obtain ⟨hm, hd⟩ := main_transverse_of_representatives (P i) hw Q he hx hn
  refine ⟨hm, hd, fun d => ?_⟩
  obtain ⟨b', o', u', hc', -, -, hd', hr⟩ := exists_comparison hk ht hs hi d
  exact hd'.mp ((hregular i b' o' u' hc').2.2 d hr)

end AlgebraicCurve.Divisor.ThetaCycle
