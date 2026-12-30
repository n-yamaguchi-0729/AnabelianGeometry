/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.CanonicalDivisorGenusRiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.EqGenusFFEllSubEllEq
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllAddEqOrd
public import Nyll.AlgebraicCurves.Divisors.Principal.MemPrincipalEllPosAdd
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelRiemannRoch

/-! # The canonical class reconstructed from degree and section dimensions -/

@[expose] public section

namespace AlgebraicCurve.Divisor

variable {K F L : Type*} [Field K] [Field F] [Algebra K F]

/-- Section dimension is unchanged by replacing a divisor by any other
representative of its class. -/
theorem ell_eq_of_isPrincipal_sub {A B : Divisor K F} (h : IsPrincipal (A - B)) :
    ell A = ell B := by
  obtain ⟨f, hf, hv⟩ := h
  have he := ell_add_of_forall_eq_ord B hf hv
  rw [add_comm, sub_add_cancel] at he
  exact he

/-- The numerical characterization of the canonical class. -/
def IsCanonicalClass (W : Divisor K F) : Prop :=
  W.degree = 2 * (genusFF K F : ℤ) - 2 ∧ ell W = genusFF K F

variable [IsAlgClosed K] [IsCurveOver K F]

/-- Evaluating Riemann–Roch at zero and at the canonical divisor gives
both numerical invariants of the class. -/
theorem isCanonicalClass_of_riemannRoch (p : Place K F) {W : Divisor K F}
    (hW : ∀ D, (ell D : ℤ) - ell (W - D) = degree D + 1 - genusFF K F) :
    IsCanonicalClass W := by
  have hc := constantsAreBase_of_deg_eq_one p (IsCurveOver.deg_eq_one_of_isAlgClosed p)
  have h := hW 0
  have h' := hW W
  rw [sub_zero, map_zero, ell_zero_eq_one_of_constantsAreBase hc] at h
  rw [sub_self, ell_zero_eq_one_of_constantsAreBase hc] at h'
  unfold IsCanonicalClass
  omega

variable [Algebra.EssFiniteType K F]

/-- Existence follows from the function-field Riemann–Roch theorem. -/
theorem exists_isCanonicalClass (p : Place K F) : ∃ W : Divisor K F, IsCanonicalClass W := by
  obtain ⟨W, hw⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  exact ⟨W, isCanonicalClass_of_riemannRoch p hw⟩

/-- The numerical criterion forces the Riemann–Roch identity for all divisors.
In particular no choice of differential is needed in the reconstruction. -/
theorem IsCanonicalClass.riemannRoch (p : Place K F) {W : Divisor K F}
    (hW : IsCanonicalClass W) (D : Divisor K F) :
    (ell D : ℤ) - ell (W - D) = degree D + 1 - genusFF K F := by
  obtain ⟨C, hc⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  have hC := isCanonicalClass_of_riemannRoch p hc
  have hd : degree (C - W) = 0 := by rw [map_sub, hC.1, hW.1, sub_self]
  have hp : 0 < ell (C - W) := by
    have he := hc W
    rw [hW.1, hW.2] at he
    omega
  have hpr : IsPrincipal (C - D - (W - D)) := by
    rw [sub_sub_sub_cancel_right]
    exact mem_principal.mp (principal_of_section hd hp)
  rw [← ell_eq_of_isPrincipal_sub hpr, hc]

/-- All and only the divisors of the numerically recognized canonical
class are obtained by changing any canonical divisor by a principal divisor. -/
theorem IsCanonicalClass.iff_isPrincipal_sub (p : Place K F) {W : Divisor K F}
    (hW : IsCanonicalClass W) (C : Divisor K F) :
    IsCanonicalClass C ↔ IsPrincipal (W - C) := by
  constructor
  · intro hc
    have hd : degree (W - C) = 0 := by rw [map_sub, hW.1, hc.1, sub_self]
    have he := hW.riemannRoch p C
    rw [hc.1, hc.2] at he
    exact mem_principal.mp (principal_of_section hd (by omega))
  · intro h
    have hd := degree_eq_zero_of_isPrincipal h
    rw [map_sub] at hd
    exact ⟨(sub_eq_zero.mp hd).symm.trans hW.1, (ell_eq_of_isPrincipal_sub h).symm.trans hW.2⟩

variable [Field L] [Algebra K L] [IsCurveOver K L] [Algebra.EssFiniteType K L]
  (e : Place K F ≃ Place K L)
  (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)

include he

/-- A bijection preserving principal divisors already determines the genus. -/
theorem genusFF_eq_of_principal (p : Place K F) : genusFF K F = genusFF K L := by
  obtain ⟨W, hw⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  have hc := constantsAreBase_of_deg_eq_one (e p) (IsCurveOver.deg_eq_one_of_isAlgClosed (e p))
  apply eq_genusFF_of_forall_ell_sub_ell_eq hc (Kc := Finsupp.domCongr e W)
  intro D
  obtain ⟨A, rfl⟩ := (Finsupp.domCongr e).surjective D
  rw [← map_sub, ell_domCongr e he p, ell_domCongr e he p, degree_domCongr, hw]

/-- The place correspondence recovers the canonical class in both directions. -/
theorem isCanonicalClass_domCongr_iff (p : Place K F) (W : Divisor K F) :
    IsCanonicalClass (Finsupp.domCongr e W) ↔ IsCanonicalClass W := by
  unfold IsCanonicalClass
  rw [degree_domCongr, ell_domCongr e he p, ← genusFF_eq_of_principal e he p]

end AlgebraicCurve.Divisor
