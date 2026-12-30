/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.CharP.Algebra
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCriticalCycleTransport
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaFrobeniusMultiplier

/-! # The cyclic critical locus over the algebraic closure of a finite field -/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open CategoryTheory

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {k K F L : Type u} [Field k] [Finite k] [Field K] [IsAlgClosed K]
  [Algebra k K] [Algebra.IsAlgebraic k K]
  [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  [Field L] [Algebra K L] [IsCurveOver K L] [Algebra.EssFiniteType K L]
  (M : CurveModel K F) {C : Scheme.{u}} [IsIntegral C]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (π : M.C ≅ Limits.pullback c (specMap k K))
  (hπ : π.hom ≫ Limits.pullback.snd c (specMap k K) = M.toBase)
  (e : Place K F ≃ Place K L)
  (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
  {W : Divisor K F} {W' : Divisor K L} {X : Fin 3 → Divisor K F}

include hπ he in
/-- The source model over the finite field supplies a common multiplier for
all three theta classes. This applies also in characteristic two. -/
theorem criticalCycle_domCongr_iff_of_finiteField (hw : IsCanonicalClass W)
    (hw' : IsCanonicalClass W') (hg : 2 ≤ genusFF K F)
    (hx : ∀ j, ReducedStar (X j)) (P : Fin 3 → Place K F) :
    IsCriticalCycle W' (Finsupp.domCongr e ∘ X) (e ∘ P) ↔ IsCriticalCycle W X P := by
  obtain ⟨m, hm, hp, ha⟩ := M.exists_avoidsTheta_multiplier c π hπ (CharP.prime_ringChar k)
    (P 0) (X := X) (fun j => (hx j).1)
  have hz : (m : K) = 0 := (CharP.cast_eq_zero_iff K (ringChar K) m).mpr
    ((Algebra.ringChar_eq k K) ▸ hp)
  exact criticalCycle_domCongr_iff e he hw hw' hg hm hz hx ha P

end AlgebraicCurve.Divisor.ThetaCycle
