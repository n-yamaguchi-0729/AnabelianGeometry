/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Finsupp.Interval
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCanonicalSystems
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelUniqueSystem

/-! # Recovering the regular theta locus and its Gauss correspondence -/

@[expose] public section

namespace AlgebraicCurve.Divisor

variable {K F L : Type*} [Field K] [Field F] [Algebra K F]

/-- The locus of degree genus-minus-one classes with a unique effective
representative, expressed in terms of the dimension of sections. -/
def IsThetaStar (A : Divisor K F) : Prop :=
  A.degree = (genusFF K F : ℤ) - 1 ∧ ell A = 1

/-- The Gauss correspondence on effective representatives, realized by
containment in a canonical zero divisor. -/
def GaussIncidence (E H : Divisor K F) : Prop :=
  IsThetaStar E ∧ 0 ≤ E ∧ IsCanonicalClass H ∧ E ≤ H

/-- For a fixed canonical divisor, only finitely many effective divisors
can occur in the Gauss correspondence. -/
theorem finite_gaussIncidence (H : Divisor K F) :
    {E | GaussIncidence E H}.Finite := by
  classical
  exact (Set.finite_Icc 0 H).subset fun _ h => ⟨h.2.1, h.2.2.2⟩

variable [IsAlgClosed K] [IsCurveOver K F]

omit [IsAlgClosed K] in
/-- Any representative of the same class has the same theta test. -/
theorem isThetaStar_iff_of_principal {A B : Divisor K F} (h : IsPrincipal (A - B)) :
    IsThetaStar A ↔ IsThetaStar B := by
  have hd := degree_eq_zero_of_isPrincipal h
  rw [map_sub] at hd
  unfold IsThetaStar
  rw [sub_eq_zero.mp hd, ell_eq_of_isPrincipal_sub h]

/-- The section condition on theta is exactly uniqueness in the complete
system. All its effective representatives then coincide. -/
theorem isThetaStar_iff_unique (p : Place K F) (A : Divisor K F) :
    IsThetaStar A ↔ A.degree = (genusFF K F : ℤ) - 1 ∧
      ∃! E, E ∈ completeLinearSystem A := by
  unfold IsThetaStar
  rw [ell_eq_one_iff_unique_representative p]

variable [Algebra.EssFiniteType K F]

/-- Every effective member of a canonical system is numerically canonical
and conversely. -/
theorem mem_canonicalSystem_iff (p : Place K F) {W : Divisor K F} (hW : IsCanonicalClass W)
    (H : Divisor K F) : H ∈ completeLinearSystem W ↔ 0 ≤ H ∧ IsCanonicalClass H := by
  rw [hW.iff_isPrincipal_sub p]
  have flip (A B : Divisor K F) (h : IsPrincipal (A - B)) : IsPrincipal (B - A) := by
    have ht := neg_mem (mem_principal.mpr h)
    rw [neg_sub] at ht
    exact mem_principal.mp ht
  exact ⟨fun h => ⟨h.1, flip H W h.2⟩, fun h => ⟨h.1, flip W H h.2⟩⟩

/-- The canonical complement of a theta class again lies on the same
locus. This uses the exact degree shift by genus minus one. -/
theorem IsThetaStar.canonical_sub (p : Place K F) {E H : Divisor K F}
    (hE : IsThetaStar E) (hH : IsCanonicalClass H) : IsThetaStar (H - E) := by
  have h := hH.riemannRoch p E
  rw [hE.1, hE.2] at h
  refine ⟨?_, by omega⟩
  rw [map_sub, hH.1, hE.1]
  omega

/-- The canonical complement involution fixes the Gauss image. -/
theorem GaussIncidence.complement (p : Place K F) {E H : Divisor K F}
    (h : GaussIncidence E H) : GaussIncidence (H - E) H :=
  ⟨h.1.canonical_sub p h.2.2.1, sub_nonneg.mpr h.2.2.2, h.2.2.1,
    sub_le_self H h.2.1⟩

/-- A regular effective theta representative determines a unique canonical
zero divisor through it, in every characteristic. -/
theorem existsUnique_gaussIncidence (p : Place K F) {E : Divisor K F}
    (hE : IsThetaStar E) (he : 0 ≤ E) : ∃! H, GaussIncidence E H := by
  obtain ⟨W, hw⟩ := exists_isCanonicalClass p
  obtain ⟨H, ⟨hH, hle⟩, hu⟩ :=
    (ell_sub_eq_one_iff_unique_containing p W E he).mp (hE.canonical_sub p hw).2
  refine ⟨H, ⟨hE, he, ((mem_canonicalSystem_iff p hw H).mp hH).2, hle⟩, ?_⟩
  intro G hg
  exact hu G ⟨(mem_canonicalSystem_iff p hw G).mpr ⟨he.trans hg.2.2.2, hg.2.2.1⟩, hg.2.2.2⟩

variable [Field L] [Algebra K L] [IsCurveOver K L] [Algebra.EssFiniteType K L]
  (e : Place K F ≃ Place K L)
  (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)

include he

/-- Principal-divisor transport identifies the two regular theta loci. -/
theorem isThetaStar_domCongr_iff (p : Place K F) (A : Divisor K F) :
    IsThetaStar (Finsupp.domCongr e A) ↔ IsThetaStar A := by
  unfold IsThetaStar
  rw [degree_domCongr, ell_domCongr e he p, ← genusFF_eq_of_principal e he p]

/-- The recovered map on canonical systems intertwines the two Gauss
correspondences, even before it is known to be projective semilinear. -/
theorem gaussIncidence_domCongr_iff (p : Place K F) (E H : Divisor K F) :
    GaussIncidence (Finsupp.domCongr e E) (Finsupp.domCongr e H) ↔ GaussIncidence E H := by
  have h0 := domCongr_le_iff e 0 E
  rw [map_zero] at h0
  unfold GaussIncidence
  rw [isThetaStar_domCongr_iff e he p, h0, isCanonicalClass_domCongr_iff e he p,
    domCongr_le_iff]

end AlgebraicCurve.Divisor
