/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.ArithmeticAbelianizationDisplacement
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.FrobeniusSectionCosets
public import Mathlib.Tactic.Group

/-!
# Recovering full decomposition subgroups from inertia and Frobenius values

Two compact subgroups with the same full arithmetic-kernel intersection
and a common Frobenius lift coincide. Their continuous arithmetic sections
through that lift are constructed inside the original subgroups, and agree
because Frobenius topologically generates the original constant Galois group.

If instead one abelianized Frobenius value is common, the actual geometric
abelianization-kernel formula constructs a geometric conjugator making the
lifts equal. Thus full inertia together with the original Frobenius coset
recovers the entire geometric conjugacy family of decomposition subgroups.
Intersections between different cusp cosets are not required to be empty.
-/

@[expose] public section

noncomputable section

open ProCGroups.Generation ProCGroups.Abelian
open scoped IsMulCommutative

namespace AnabelianGeometry.FiniteField

universe u v

private theorem subgroup_le_of_shared_section
    {P Γ : Type*} [Group P] [TopologicalSpace P]
    [Group Γ] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) (D E : Subgroup P) (s : Γ →ₜ* P)
    (hs : ∀ γ, π (s γ) = γ)
    (hsD : s.toMonoidHom.range ≤ D) (hsE : s.toMonoidHom.range ≤ E)
    (hI : D ⊓ π.toMonoidHom.ker ≤ E ⊓ π.toMonoidHom.ker) : D ≤ E := by
  intro x hx
  have hi : x * (s (π x))⁻¹ ∈ D ⊓ π.toMonoidHom.ker := by
    refine ⟨D.mul_mem hx (D.inv_mem (hsD ⟨π x, rfl⟩)), ?_⟩
    change π (x * (s (π x))⁻¹) = 1
    rw [map_mul, map_inv, hs, mul_inv_cancel]
  have h : (x * (s (π x))⁻¹) * s (π x) ∈ E :=
    E.mul_mem (hI hi).1 (hsE ⟨π x, rfl⟩)
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h

variable (k κ : Type u) [Field k] [Fintype k] [Field κ]
  [Algebra k κ] [Algebra.IsAlgebraic k κ] [IsAlgClosed κ]
  {P : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [TotallyDisconnectedSpace P]
  (π : P →ₜ* Gal(κ/k))

/-- The same full inertia and one common actual Frobenius lift determine
a compact subgroup exactly. Splittings through the lift are constructed
inside both subgroups and proved equal on the original arithmetic group. -/
theorem finiteField_subgroup_eq_of_inertia_eq_of_frobenius_mem
    (D E : Subgroup P) [CompactSpace D] [CompactSpace E]
    (hI : D ⊓ π.toMonoidHom.ker = E ⊓ π.toMonoidHom.ker)
    (d : P) (hdD : d ∈ D) (hdE : d ∈ E)
    (hdπ : π d = FiniteField.frobeniusAlgEquivOfAlgebraic k κ) : D = E := by
  let ιD : D →ₜ* P := ⟨D.subtype, continuous_subtypeVal⟩
  let ιE : E →ₜ* P := ⟨E.subtype, continuous_subtypeVal⟩
  let πD := π.comp ιD
  let πE := π.comp ιE
  obtain ⟨sD, hsD, hsDF⟩ :=
    exists_finiteField_section_through_frobenius k κ πD ⟨d, hdD⟩ hdπ
  obtain ⟨sE, hsE, hsEF⟩ :=
    exists_finiteField_section_through_frobenius k κ πE ⟨d, hdE⟩ hdπ
  let s := ιD.comp sD
  let t := ιE.comp sE
  have hst : s = t := by
    apply continuousMonoidHom_ext_of_topologicallyGenerates
      (finiteField_frobenius_topologicallyGenerates k κ)
    intro γ hγ
    have hγF : γ = FiniteField.frobeniusAlgEquivOfAlgebraic k κ :=
      Set.mem_singleton_iff.mp hγ
    subst γ
    change (sD (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)).val =
      (sE (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)).val
    exact (congrArg Subtype.val hsDF).trans (congrArg Subtype.val hsEF).symm
  have hs : ∀ γ, π (s γ) = γ := hsD
  have hsrangeD : s.toMonoidHom.range ≤ D := by
    rintro x ⟨γ, rfl⟩
    exact (sD γ).property
  have hsrangeE : s.toMonoidHom.range ≤ E := by
    rw [hst]
    rintro x ⟨γ, rfl⟩
    exact (sE γ).property
  exact le_antisymm
    (subgroup_le_of_shared_section π D E s hs hsrangeD hsrangeE hI.le)
    (subgroup_le_of_shared_section π E D s hs hsrangeE hsrangeD hI.symm.le)

omit [Fintype k] [Algebra.IsAlgebraic k κ] [IsAlgClosed κ]
  [IsTopologicalGroup P] [T2Space P] [TotallyDisconnectedSpace P] in
private theorem map_conj_inf_arithmeticKernel
    [IsMulCommutative π.toMonoidHom.ker]
    (D : Subgroup P) (a : π.toMonoidHom.ker) :
    D.map (MulAut.conj (a : P)).toMonoidHom ⊓ π.toMonoidHom.ker =
      D ⊓ π.toMonoidHom.ker := by
  have hconj (b : π.toMonoidHom.ker) : (a : P) * (b : P) * (a : P)⁻¹ = b := by
    exact congrArg Subtype.val (show a * b * a⁻¹ = b from by
      rw [mul_comm a b, mul_assoc, mul_inv_cancel, mul_one])
  ext x
  constructor
  · rintro ⟨⟨d, hd, hdx⟩, hx⟩
    have hdA : d ∈ π.toMonoidHom.ker := by
      have h := congrArg π hdx
      change π ((a : P) * d * (a : P)⁻¹) = π x at h
      have ha : π (a : P) = 1 := a.property
      rw [map_mul, map_mul, map_inv, ha, one_mul, inv_one, mul_one] at h
      exact h.trans hx
    have hself : (MulAut.conj (a : P)) d = d := hconj ⟨d, hdA⟩
    exact ⟨(hself.symm.trans hdx) ▸ hd, hx⟩
  · rintro ⟨hxD, hxA⟩
    exact ⟨⟨x, hxD, hconj ⟨x, hxA⟩⟩, hxA⟩

variable [CompactSpace P] [IsMulCommutative π.toMonoidHom.ker]

/-- Once the full inertia subgroup is known, even one common original
abelianized Frobenius value constructs a geometric conjugacy of the entire
compact decomposition subgroups. The conjugator is recovered from the
actual arithmetic-abelianization kernel, retaining all wild inertia. -/
theorem finiteField_exists_geometric_conjugate_of_inertia_eq_of_common_abelianizedFrobenius
    (D E : Subgroup P) [CompactSpace D] [CompactSpace E]
    (hI : D ⊓ π.toMonoidHom.ker = E ⊓ π.toMonoidHom.ker)
    (hcommon : (ArithmeticSection.abelianizedFrobeniusValues k κ π D ∩
      ArithmeticSection.abelianizedFrobeniusValues k κ π E).Nonempty) :
    ∃ a : π.toMonoidHom.ker, D.map (MulAut.conj (a : P)).toMonoidHom = E := by
  obtain ⟨z, hzD, hzE⟩ := hcommon
  obtain ⟨x, hx, hχx⟩ := hzD
  obtain ⟨y, hy, hχy⟩ := hzE
  obtain ⟨hxD, hxπ⟩ := (ArithmeticSection.mem_frobeniusValues_iff k κ π D x).mp hx
  obtain ⟨hyE, hyπ⟩ := (ArithmeticSection.mem_frobeniusValues_iff k κ π E y).mp hy
  let A := π.toMonoidHom.ker
  let w : A := ⟨x * y⁻¹, by
    change π (x * y⁻¹) = 1
    rw [map_mul, map_inv, hxπ, hyπ, mul_inv_cancel]⟩
  have hzero : TopologicalAbelianization.mk P (w : P) = 1 := by
    change TopologicalAbelianization.mk P (x * y⁻¹) = 1
    rw [map_mul, map_inv, hχx, hχy, mul_inv_cancel]
  have hw : w ∈ (conjugationDifference A y).range := by
    rw [← finiteField_abelianization_restrict_kernel_eq_displacement k κ π y hyπ]
    exact hzero
  obtain ⟨a, ha⟩ := hw
  have hraw : y * (a : P) * y⁻¹ / (a : P) = (w : P) := congrArg Subtype.val ha
  have hcomm : (a : P) * (w : P) = (w : P) * (a : P) :=
    congrArg Subtype.val (mul_comm a w)
  have hxy : (a : P) * x * (a : P)⁻¹ = y := by
    have hxw : x = (w : P) * y := by
      change x = (x * y⁻¹) * y
      group
    rw [hxw, ← mul_assoc (a : P) (w : P) y, hcomm, ← hraw]
    simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
  let H := D.map (MulAut.conj (a : P)).toMonoidHom
  have : CompactSpace H := by
    apply isCompact_iff_compactSpace.mp
    change IsCompact ((MulAut.conj (a : P)) '' (D : Set P))
    exact (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace D)).image
      ((continuous_const.mul continuous_id).mul continuous_const)
  have hHI : H ⊓ π.toMonoidHom.ker = E ⊓ π.toMonoidHom.ker :=
    (map_conj_inf_arithmeticKernel k κ π D a).trans hI
  have hyH : y ∈ H := ⟨x, hxD, hxy⟩
  exact ⟨a, finiteField_subgroup_eq_of_inertia_eq_of_frobenius_mem k κ π H E
    hHI y hyH hyE hyπ⟩

/-- Equality of the original Frobenius value cosets, together with the
recovered full inertia, recovers one entire geometric conjugacy family.
The source Frobenius lift is an actual element of the original subgroup. -/
theorem finiteField_exists_geometric_conjugate_of_inertia_eq_of_abelianizedFrobeniusValues_eq
    (D E : Subgroup P) [CompactSpace D] [CompactSpace E]
    (hI : D ⊓ π.toMonoidHom.ker = E ⊓ π.toMonoidHom.ker)
    (hvalues : ArithmeticSection.abelianizedFrobeniusValues k κ π D =
      ArithmeticSection.abelianizedFrobeniusValues k κ π E)
    (d : P) (hdD : d ∈ D)
    (hdπ : π d = FiniteField.frobeniusAlgEquivOfAlgebraic k κ) :
    ∃ a : π.toMonoidHom.ker, D.map (MulAut.conj (a : P)).toMonoidHom = E := by
  have hmem : TopologicalAbelianization.mk P d ∈
      ArithmeticSection.abelianizedFrobeniusValues k κ π D :=
    ⟨d, (ArithmeticSection.mem_frobeniusValues_iff k κ π D d).mpr ⟨hdD, hdπ⟩, rfl⟩
  exact finiteField_exists_geometric_conjugate_of_inertia_eq_of_common_abelianizedFrobenius
    k κ π D E hI ⟨TopologicalAbelianization.mk P d, hmem, hvalues ▸ hmem⟩

end AnabelianGeometry.FiniteField
