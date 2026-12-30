/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.JacobianVarieties.Generalized.LocalUnitQuotient

/-!
# Frobenius on classes supported on the reduced boundary

A semilinear automorphism over a power map, fixing the marked places
individually, acts by the corresponding integer on their local units.
We keep the translated representative, so the statement can be used
with an Abel correspondence before it is known to descend to Pic⁰.
-/

public section

namespace AlgebraicCurve.Modulus

open IsLocalRing

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  (g : SemilinearAut K F) (q : ℕ) (hg : ∀ a, SemilinearAut.baseAut g a = a ^ q)

include hg in
private theorem residue_pow_of_semilinearAut (v w : Place K F)
    (hw : g • v = w) (a : K) (x : v.toValuationSubring) (y : w.toValuationSubring)
    (hx : residue _ x = algebraMap K v.ResidueField a) (hy : (y : F) = g • (x : F)) :
    residue _ y = algebraMap K w.ResidueField (a ^ q) := by
  subst w
  have he : y = SemilinearAut.smulValuationSubringEquiv g v.toValuationSubring x := Subtype.ext hy
  rw [he, ← hg, ← SemilinearAut.smulResidueRingEquiv_algebraMap g v, ← hx]
  rfl

variable [IsAlgClosed K] [IsCurveOver K F]

include hg in
private theorem reducedJet_pow_of_semilinearAut (v : Place K F) (hv : g • v = v)
    (n : ℕ) (hn : n = 1) (x y : v.toValuationSubringˣ)
    (hy : ((y : v.toValuationSubring) : F) = g • ((x : v.toValuationSubring) : F)) :
    LubinTate.Valuations.unitReduction ((maximalIdeal v.toValuationSubring) ^ n) y =
      LubinTate.Valuations.unitReduction ((maximalIdeal v.toValuationSubring) ^ n) x ^ q := by
  have hr := v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v)
  obtain ⟨a, ha⟩ := hr (residue _ (x : v.toValuationSubring))
  have he := residue_pow_of_semilinearAut g q hg v v hv a x y ha.symm hy
  rw [map_pow, ha] at he
  rw [hn, pow_one]
  apply Units.ext
  exact he

variable (m : Modulus K F) (hm : ∀ v, m v ≠ 0 → m v = 1)
  (hfix : ∀ v, m v ≠ 0 → g • v = v)

include hg hm hfix in
/-- For a class in the kernel of the map to Pic⁰, the translate of a
representative by a split Frobenius represents its q-fold multiple. -/
theorem exists_divAwayZero_frobenius_of_toPic0_eq_zero
    (z : m.ClassGroupZero) (hz : m.toPic0 z = 0) :
    ∃ D E : m.divAwayZero, m.mkZero D = z ∧ m.mkZero E = q • z ∧
      (E : Divisor K F) = g • (D : Divisor K F) := by
  have hmem : z ∈ m.unitBoundary.range := by
    rw [m.range_unitBoundary]
    exact hz
  obtain ⟨x, rfl⟩ := hmem
  let a := x.toMul
  let b : m.awayUnits := ⟨Units.map (SemilinearAut.toRingAut g).toMonoidHom a.val, by
    intro v hv
    change v.ord (g • (a.val : F)) = 0
    have he := SemilinearAut.ord_smul g v (a.val : F)
    rw [hfix v hv] at he
    exact he.trans (a.property v hv)⟩
  refine ⟨m.unitDivisor a, m.unitDivisor b, rfl, ?_, ?_⟩
  · have hf : m.jetMap b = m.jetMap a ^ q := by
      funext v
      apply reducedJet_pow_of_semilinearAut g q hg v.val (hfix _ v.property) (m v.val)
        (hm _ v.property) (m.localUnit a _ v.property) (m.localUnit b _ v.property)
      rw [localUnit_coe, localUnit_coe]
      rfl
    apply Multiplicative.ofAdd.injective
    change Multiplicative.ofAdd (m.unitBoundary (Additive.ofMul b)) =
      Multiplicative.ofAdd (m.unitBoundary (Additive.ofMul a)) ^ q
    rw [← m.jetBoundary_jetMap, ← m.jetBoundary_jetMap, hf, map_pow]
  · ext w
    obtain ⟨v, rfl⟩ : ∃ v : Place K F, g • v = w := ⟨g⁻¹ • w, smul_inv_smul g w⟩
    rw [SemilinearAut.divisor_smul_apply_smul g, unitDivisor_apply, unitDivisor_apply]
    exact SemilinearAut.ord_smul g v (a.val : F)

end AlgebraicCurve.Modulus
