/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPicardDescent
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ReducedBoundaryFrobenius

/-!
# The cyclotomic relation after an equivariant Abel correspondence

Frobenius commutes with the given correspondence on the open points.
Evaluation on the translated principal divisor then detects the
cyclotomic relation on its image in the target Picard group.
-/

public section

namespace AlgebraicCurve

variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]

/-- Translating a point difference with a fixed base place. -/
theorem Pic0.smul_placeDifference_of_fixed [HasPrincipalDivisors K L]
    (g : SemilinearAut K L) (p : Place K L) (hp : p.deg = 1)
    (hfix : g • p = p) (v : Place K L) :
    g • Pic0.placeDifference p hp v = Pic0.placeDifference p hp (g • v) := by
  rw [placeDifference, placeDifference, pointedClass_mk, pointedClass_mk,
    SemilinearAut.pic0_smul_mk]
  apply congrArg Pic0.mk
  apply Subtype.ext
  change g • (Finsupp.single v (1 : ℤ) -
    Finsupp.single p (Divisor.degree (Finsupp.single v 1))) =
    Finsupp.single (g • v) 1 - Finsupp.single p (Divisor.degree (Finsupp.single (g • v) 1))
  rw [smul_sub, SemilinearAut.smul_single, SemilinearAut.smul_single, hfix,
    Divisor.degree_single, Divisor.degree_single, SemilinearAut.deg_smul]

namespace Modulus

variable
  (m : Modulus K F) (n : Modulus K L)
  (g : SemilinearAut K F) (h : SemilinearAut K L)
  (p : Place K F) (hp : m p = 0) (hd : p.deg = 1)
  (t : Place K L) (ht : n t = 0) (he : t.deg = 1)

private theorem abelProjection_translate
    (f : m.ClassGroupZero →+ Pic0 K L)
    (hf : ∀ v, m v = 0 → f (m.classAbel p hp hd (g • v)) = h • f (m.classAbel p hp hd v))
    (D E : m.divAwayZero) (hE : (E : Divisor K F) = g • (D : Divisor K F)) :
    f (m.mkZero E) = h • f (m.mkZero D) := by
  classical
  let a := m.classAbel p hp hd
  rw [← m.evaluation_classAbel_degreeZero p hp hd E,
    ← m.evaluation_classAbel_degreeZero p hp hd D]
  change f (∑ v ∈ E.val.support, E.val v • a v) = h • f (∑ v ∈ D.val.support, D.val v • a v)
  rw [map_sum, map_sum, Finset.smul_sum]
  have hc (v : Place K F) : E.val (g • v) = D.val v := by
    rw [hE, SemilinearAut.divisor_smul_apply_smul]
  have hs (v : Place K F) : g • v ∈ E.val.support ↔ v ∈ D.val.support := by
    rw [Finsupp.mem_support_iff, hc, Finsupp.mem_support_iff]
  symm
  refine Finset.sum_bij (fun v _ => g • v) (fun v hv => (hs v).mpr hv)
    (fun _ _ _ _ e => MulAction.injective g e) ?_ ?_
  · intro v hv
    refine ⟨g⁻¹ • v, (hs _).mp ?_, smul_inv_smul g v⟩
    rwa [smul_inv_smul]
  · intro v hv
    have hv' : m v = 0 := by
      by_contra hm
      exact Finsupp.mem_support_iff.mp hv (D.property.1 v hm)
    rw [map_zsmul, map_zsmul, hc, SemilinearAut.smul_zsmul, hf v hv']

/-- The image of the reduced kernel satisfies the Frobenius relation in
the ordinary target Jacobian. The open family need only cover the source. -/
theorem toPic0_frobenius_of_equivariant_abel [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K L]
    (θ : m.ClassGroupZero ≃+ n.ClassGroupZero) {ι : Type*}
    (x : ι → Place K F) (y : ι → Place K L)
    (hx : ∀ v, m v = 0 → ∃ i, x i = v) (hy : ∀ i, n (y i) = 0)
    (hθ : ∀ i, θ (m.classAbel p hp hd (x i)) = n.classAbel t ht he (y i))
    (τ : ι → ι) (hτ : ∀ i, g • x i = x (τ i)) (hτ' : ∀ i, h • y i = y (τ i))
    (ht' : h • t = t) (q : ℕ) (hg : ∀ a, SemilinearAut.baseAut g a = a ^ q)
    (hm : ∀ v, m v ≠ 0 → m v = 1) (hfix : ∀ v, m v ≠ 0 → g • v = v)
    (z : m.ClassGroupZero) (hz : m.toPic0 z = 0) :
    h • n.toPic0 (θ z) = q • n.toPic0 (θ z) := by
  let f := n.toPic0.comp θ.toAddMonoidHom
  have hf (v : Place K F) (hv : m v = 0) :
      f (m.classAbel p hp hd (g • v)) = h • f (m.classAbel p hp hd v) := by
    obtain ⟨i, rfl⟩ := hx v hv
    change n.toPic0 (θ (m.classAbel p hp hd (g • x i))) =
      h • n.toPic0 (θ (m.classAbel p hp hd (x i)))
    rw [hτ, hθ, hθ, n.toPic0_classAbel_of_away t ht he _ (hy _),
      n.toPic0_classAbel_of_away t ht he _ (hy _),
      Pic0.smul_placeDifference_of_fixed h t he ht', hτ']
  obtain ⟨D, E, hD, hE, hED⟩ :=
    m.exists_divAwayZero_frobenius_of_toPic0_eq_zero g q hg hm hfix z hz
  have hu := m.abelProjection_translate g h p hp hd f hf D E hED
  rw [hD, hE, map_nsmul] at hu
  exact hu.symm

end Modulus

end AlgebraicCurve
