/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGaussSection
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaFiberTransport
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaMultiplication

/-! # Transport of canonical sections through their zero divisors -/

public section

namespace AlgebraicCurve.Divisor

variable {K F L : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
  {D W : Divisor K F}

/-- Containment of an effective representative gives the two factors
of the canonical section, including its prescribed scalar. -/
theorem isGaussSection_of_le {α : LSpace W} (hn : α.val ≠ 0)
    {E : Divisor K F} (he : E ∈ completeLinearSystem D) (hle : E ≤ divOf α.val + W) :
    IsGaussSection D α := by
  obtain ⟨x, hx, hmx, hv⟩ := exists_section_of_mem_completeLinearSystem he
  have hm : α.val ∈ LSpace (W - E) := by
    refine mem_lSpace_iff_ord.mpr (.inr ?_)
    intro v
    have h := hle v
    rw [add_apply, divOf_coeff] at h
    rw [sub_apply]
    omega
  have hxy : ∀ v, (W - D - (W - E)) v = v.ord x := by
    rw [sub_sub_sub_cancel_left]
    exact hv
  rw [← lSpace_map_mulLeft_of_difference hx hxy] at hm
  obtain ⟨y, hy, hy'⟩ := hm
  exact ⟨hn, x, hmx, y, hy, hy'.symm⟩

variable [Field L] [Algebra K L] [IsCurveOver K L]
  (e : Place K F ≃ Place K L)
  (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)

include he in
/-- Any nonzero section has a transported nonzero representative
with exactly the given zero divisor. -/
theorem exists_section_domCongr {α : LSpace W} (hn : α.val ≠ 0) :
    ∃ β : LSpace (Finsupp.domCongr e W), β.val ≠ 0 ∧
      divOf β.val + Finsupp.domCongr e W = Finsupp.domCongr e (divOf α.val + W) := by
  obtain ⟨y, hy, hy'⟩ := (he (divOf α.val)).mpr (mem_principal.mp (divOf_mem_principal hn))
  have hd : divOf y = Finsupp.domCongr e (divOf α.val) := by
    apply Finsupp.ext
    intro v
    rw [divOf_coeff, hy']
  have h0 : 0 ≤ divOf α.val + W := by
    intro v
    rw [zero_apply, add_apply, divOf_coeff]
    have h := (mem_lSpace_iff_ord.mp α.property).resolve_left hn v
    omega
  have ht := (domCongr_le_iff e 0 _).mpr h0
  rw [map_zero, map_add, ← hd] at ht
  refine ⟨⟨y, mem_lSpace_iff_ord.mpr (.inr ?_)⟩, hy, ?_⟩
  · intro v
    have h := ht v
    rw [zero_apply, add_apply, divOf_coeff] at h
    omega
  · change divOf y + _ = _
    rw [hd, map_add]

variable [IsAlgClosed K] [Algebra.EssFiniteType K F]

include he in
/-- Corresponding zero divisors take a Gauss section to a Gauss section. -/
theorem IsGaussSection.domCongr (p : Place K F) (hw : IsCanonicalClass W)
    (hd : IsThetaStar D) {α : LSpace W} (h : IsGaussSection D α)
    {β : LSpace (Finsupp.domCongr e W)} (hn : β.val ≠ 0)
    (hz : divOf β.val + Finsupp.domCongr e W = Finsupp.domCongr e (divOf α.val + W)) :
    IsGaussSection (Finsupp.domCongr e D) β := by
  obtain ⟨E, hE, hi⟩ := h.incidence p hw hd
  refine isGaussSection_of_le hn (E := Finsupp.domCongr e E) ⟨?_, ?_⟩ ?_
  · have h0 := (domCongr_le_iff e 0 _).mpr hE.1
    rw [map_zero] at h0
    exact h0
  · rw [← map_sub, he]
    exact hE.2
  · rw [hz, domCongr_le_iff]
    exact hi.2.2.2

end AlgebraicCurve.Divisor
