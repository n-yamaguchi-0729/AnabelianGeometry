/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardDegree
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.JacobianVarieties.Generalized.DivisorClasses
public import Nyll.JacobianVarieties.Generalized.ModulusClassAbel
public import Nyll.JacobianVarieties.Generalized.ModulusEvaluation
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Set.Image

/-! # Principal divisors and complete linear systems from a pointed Abel correspondence -/

@[expose] public section

namespace AlgebraicCurve

variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]

/-- The full Abel sum on the ordinary Jacobian detects principal divisors,
with the degree condition recorded separately. -/
theorem Modulus.isPrincipal_iff_degree_and_classAbel [HasPrincipalDivisors K F]
    (m : Modulus K F) (hm : m = 0) (p : Place K F) (hp : m p = 0) (hdeg : p.deg = 1)
    (D : Divisor K F) :
    D.IsPrincipal ↔ D.degree = 0 ∧ Divisor.evaluation (m.classAbel p hp hdeg) D = 0 := by
  have haway : D ∈ m.divAway := by
    intro v hv
    exact (hv (congrArg (fun M : Modulus K F => M v) hm)).elim
  have hker (hd : D.degree = 0) :
      Divisor.evaluation (m.classAbel p hp hdeg) D = 0 ↔ D.IsPrincipal := by
    let E : m.divAwayZero := ⟨D, haway, Divisor.mem_degZero.mpr hd⟩
    have hmk : m.mkZero E = 0 ↔ D ∈ m.principal := QuotientAddGroup.eq_zero_iff E
    have hprincipal : m.principal = Divisor.principal := by
      rw [hm, Modulus.principal_zero]
    have hmem : D ∈ m.principal ↔ D ∈ Divisor.principal :=
      Iff.of_eq (congrArg (fun S : AddSubgroup (Divisor K F) => D ∈ S) hprincipal)
    rw [show Divisor.evaluation (m.classAbel p hp hdeg) D = m.mkZero E from
      m.evaluation_classAbel_degreeZero p hp hdeg E]
    exact hmk.trans (hmem.trans Divisor.mem_principal)
  constructor
  · intro h
    have hd := Divisor.degree_eq_zero_of_isPrincipal h
    exact ⟨hd, (hker hd).mpr h⟩
  · exact fun h => (hker h.1).mp h.2

namespace Divisor

/-- The effective representatives of a divisor class. -/
def completeLinearSystem (D : Divisor K F) : Set (Divisor K F) :=
  {A | 0 ≤ A ∧ (A - D).IsPrincipal}

variable (e : Place K F ≃ Place K L)

/-- Reindexing preserves every pointwise multiplicity comparison. -/
theorem domCongr_le_iff (D E : Divisor K F) :
    Finsupp.domCongr e D ≤ Finsupp.domCongr e E ↔ D ≤ E := by
  constructor
  · intro h v
    have hx : D (e.symm (e v)) ≤ E (e.symm (e v)) := h (e v)
    rw [e.symm_apply_apply] at hx
    exact hx
  · exact fun h v => h (e.symm v)

/-- Abel sums are natural for a bijection of the places and an additive
isomorphism of the target groups matching their point classes. -/
theorem evaluation_domCongr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (a : Place K F → A) (b : Place K L → B) (φ : A ≃+ B)
    (h : ∀ v, φ (a v) = b (e v)) (D : Divisor K F) :
    evaluation b (Finsupp.domCongr e D) = φ (evaluation a D) := by
  have he : (evaluation b).comp (Finsupp.domCongr e).toAddMonoidHom =
      φ.toAddMonoidHom.comp (evaluation a) := by
    apply Finsupp.addHom_ext
    intro v n
    change evaluation b (Finsupp.equivMapDomain e (Finsupp.single v n)) =
      φ (evaluation a (Finsupp.single v n))
    rw [Finsupp.equivMapDomain_single, evaluation_single, evaluation_single, map_zsmul, h]
  exact DFunLike.congr_fun he D

/-- Reindexing every effective representative recovers the entire linear
system, including the subfamilies with an imposed lower divisor bound. -/
theorem image_completeLinearSystem_of_principal
    (h : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
    (D A : Divisor K F) :
    Finsupp.domCongr e '' {B ∈ completeLinearSystem D | A ≤ B} =
      {B ∈ completeLinearSystem (Finsupp.domCongr e D) | Finsupp.domCongr e A ≤ B} := by
  apply Set.ext
  intro Y
  obtain ⟨B, rfl⟩ := (Finsupp.domCongr e).surjective Y
  rw [(Finsupp.domCongr e).injective.mem_set_image]
  change (0 ≤ B ∧ IsPrincipal (B - D)) ∧ A ≤ B ↔
    (0 ≤ Finsupp.domCongr e B ∧
      IsPrincipal (Finsupp.domCongr e B - Finsupp.domCongr e D)) ∧
      Finsupp.domCongr e A ≤ Finsupp.domCongr e B
  have hn := domCongr_le_iff e 0 B
  rw [map_zero] at hn
  rw [hn, ← map_sub, h, domCongr_le_iff]

variable [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K L]

/-- Every geometric place has degree one, so a place bijection preserves degree. -/
theorem degree_domCongr (D : Divisor K F) :
    degree (Finsupp.domCongr e D) = D.degree := by
  have he : degree.comp (Finsupp.domCongr e).toAddMonoidHom = (degree : Divisor K F →+ ℤ) := by
    apply Finsupp.addHom_ext
    intro v n
    change degree (Finsupp.equivMapDomain e (Finsupp.single v n)) = degree (Finsupp.single v n)
    simp only [Finsupp.equivMapDomain_single, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed]
  exact DFunLike.congr_fun he D

/-- A geometric Abel correspondence preserves and reflects principality
in every characteristic, without a scheme morphism inducing the bijection. -/
theorem isPrincipal_domCongr_iff_of_classAbel
    (m : Modulus K F) (n : Modulus K L) (hm : m = 0) (hn : n = 0)
    (p : Place K F) (hp : m p = 0) (q : Place K L) (hq : n q = 0)
    (φ : m.ClassGroupZero ≃+ n.ClassGroupZero)
    (hφ : ∀ v, φ (m.classAbel p hp (IsCurveOver.deg_eq_one_of_isAlgClosed p) v) =
      n.classAbel q hq (IsCurveOver.deg_eq_one_of_isAlgClosed q) (e v))
    (D : Divisor K F) : IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal := by
  rw [n.isPrincipal_iff_degree_and_classAbel hn q hq (IsCurveOver.deg_eq_one_of_isAlgClosed q),
    m.isPrincipal_iff_degree_and_classAbel hm p hp (IsCurveOver.deg_eq_one_of_isAlgClosed p),
    degree_domCongr, evaluation_domCongr e _ _ φ hφ, map_eq_zero_iff φ φ.injective]

end Divisor

end AlgebraicCurve
