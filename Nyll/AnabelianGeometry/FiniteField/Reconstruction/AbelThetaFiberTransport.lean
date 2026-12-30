/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Set.Card
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaFiber

/-! # Transport of the supports, cardinalities and admissibility of theta fibers -/

@[expose] public section

namespace AlgebraicCurve.Divisor

variable {K F L : Type*} [Field K] [Field F] [Algebra K F]

/-- The admissibility test on point supports: finiteness together with
regularity of both forced theta classes at every pair. -/
def IsAdmissibleThetaFiber (A B : Divisor K F) : Prop :=
  (thetaFiber A B).Finite ∧ ∀ t ∈ thetaFiber A B,
    IsThetaStar (A - Finsupp.single t.1 1 - Finsupp.single t.2 1) ∧
    IsThetaStar (B - Finsupp.single t.1 1 + Finsupp.single t.2 1)

variable [Field L] [Algebra K L] (e : Place K F ≃ Place K L)

/-- The transport acts on every point divisor with its specified coefficient. -/
theorem domCongr_single_place (P : Place K F) (m : ℤ) :
    Finsupp.domCongr e (Finsupp.single P m) = Finsupp.single (e P) m :=
  Finsupp.equivMapDomain_single e P m

variable [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K L]
  (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)

include he

/-- The complete base-point-free pencil condition is preserved. -/
theorem isBasePointFreePencil_domCongr_iff (p : Place K F) (A : Divisor K F) :
    IsBasePointFreePencil (Finsupp.domCongr e A) ↔ IsBasePointFreePencil A := by
  unfold IsBasePointFreePencil
  rw [ell_domCongr e he p]
  apply and_congr_right
  intro _
  constructor
  · intro h v
    have hv := h (e v)
    rw [← domCongr_single_place e, ← map_sub, ell_domCongr e he p] at hv
    exact hv
  · intro h w
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [← domCongr_single_place e, ← map_sub, ell_domCongr e he p, h]

/-- Transport of each pair in the exact fiber support. -/
theorem mem_thetaFiber_domCongr_iff (p : Place K F) (A B : Divisor K F)
    (P Q : Place K F) :
    (e P, e Q) ∈ thetaFiber (Finsupp.domCongr e A) (Finsupp.domCongr e B) ↔
      (P, Q) ∈ thetaFiber A B := by
  simp only [thetaFiber, Set.mem_ofPred_eq, ← domCongr_single_place e,
    ← map_sub, ← map_add, ell_domCongr e he p]

/-- There is a bijection of the supports regardless of finiteness. -/
theorem thetaFiber_bijOn (p : Place K F) (A B : Divisor K F) :
    Set.BijOn (e.prodCongr e) (thetaFiber A B)
      (thetaFiber (Finsupp.domCongr e A) (Finsupp.domCongr e B)) := by
  refine ⟨?_, (e.prodCongr e).injective.injOn, ?_⟩
  · rintro ⟨P, Q⟩ h
    exact (mem_thetaFiber_domCongr_iff e he p A B P Q).mpr h
  · rintro ⟨P, Q⟩ h
    obtain ⟨v, rfl⟩ := e.surjective P
    obtain ⟨w, rfl⟩ := e.surjective Q
    exact ⟨(v, w), (mem_thetaFiber_domCongr_iff e he p A B v w).mp h, rfl⟩

/-- In particular a finite support has the same number of distinct pairs. -/
theorem thetaFiber_ncard_domCongr (p : Place K F) (A B : Divisor K F) :
    (thetaFiber (Finsupp.domCongr e A) (Finsupp.domCongr e B)).ncard =
      (thetaFiber A B).ncard :=
  (thetaFiber_bijOn e he p A B).ncard_eq.symm

variable [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K L]

/-- The locus of degree genus-minus-one classes outside theta is identified. -/
theorem outsideTheta_domCongr_iff (p : Place K F) (B : Divisor K F) :
    OutsideTheta (Finsupp.domCongr e B) ↔ OutsideTheta B := by
  unfold OutsideTheta
  rw [degree_domCongr, ell_domCongr e he p, ← genusFF_eq_of_principal e he p]

/-- Every admissibility condition is visible on divisors, hence preserved
even in the absence of an algebraic map between the curves. -/
theorem isAdmissibleThetaFiber_domCongr_iff (p : Place K F) (A B : Divisor K F) :
    IsAdmissibleThetaFiber (Finsupp.domCongr e A) (Finsupp.domCongr e B) ↔
      IsAdmissibleThetaFiber A B := by
  unfold IsAdmissibleThetaFiber
  rw [← (thetaFiber_bijOn e he p A B).finite_iff_finite]
  apply and_congr_right
  intro _
  have hreg (P Q : Place K F) :
      (IsThetaStar (Finsupp.domCongr e A - Finsupp.single (e P) 1 - Finsupp.single (e Q) 1) ∧
        IsThetaStar (Finsupp.domCongr e B - Finsupp.single (e P) 1 + Finsupp.single (e Q) 1)) ↔
      (IsThetaStar (A - Finsupp.single P 1 - Finsupp.single Q 1) ∧
        IsThetaStar (B - Finsupp.single P 1 + Finsupp.single Q 1)) := by
    simp only [← domCongr_single_place e, ← map_sub, ← map_add,
      isThetaStar_domCongr_iff e he p]
  constructor
  · rintro h ⟨P, Q⟩ ht
    exact (hreg P Q).mp (h (e P, e Q) ((mem_thetaFiber_domCongr_iff e he p A B P Q).mpr ht))
  · rintro h ⟨v, w⟩ ht
    obtain ⟨P, rfl⟩ := e.surjective v
    obtain ⟨Q, rfl⟩ := e.surjective w
    exact (hreg P Q).mpr (h (P, Q) ((mem_thetaFiber_domCongr_iff e he p A B P Q).mp ht))

end AlgebraicCurve.Divisor
