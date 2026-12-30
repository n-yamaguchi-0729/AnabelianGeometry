/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Orders.MinpolyCoefficientOrder
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR

/-!
# Finite support of orders in field extensions
-/

@[expose] public section

namespace AlgebraicCurve

/-- Nonzero orders in the extension can only occur above the supports of minimal-polynomial
coefficient divisors. -/
theorem finite_setOf_ord_ne_zero_of_finite_extension {K F L : Type*}
    [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    [Algebra F L] [IsScalarTower K F L] [FiniteDimensional F L] [HasPrincipalDivisors K F]
    {f : L} (hf : f ≠ 0) : {w : Place K L | w.ord f ≠ 0}.Finite := by
  let p := minpoly F f
  let S : Set (Place K F) := ⋃ i : Set.Iio p.natDegree,
    Function.support (fun v : Place K F => v.ord (p.coeff i))
  have hS : S.Finite := Set.finite_iUnion fun i =>
    HasPrincipalDivisors.finite_setOf_ord_ne_zero (p.coeff i)
  have htilde : ((fun w : Place K L => w.restrict F) ⁻¹' S).Finite :=
    hS.preimage' fun v _ => Place.finite_setOf_restrict_eq (F' := L) v
  refine htilde.subset ?_
  intro w hw
  obtain ⟨i, hi, -, horder⟩ := w.exists_minpoly_coeff_ord_ne_zero (F := F) hf hw
  refine Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ?_⟩
  change (w.restrict F).ord (p.coeff i) ≠ 0
  exact fun hz => horder (by rw [w.ord_restrict, hz, mul_zero])

end AlgebraicCurve
