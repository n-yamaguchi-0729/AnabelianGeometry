module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.OriginalCyclicPeripheralTransport

/-! # Comparing projected actual peripheral intersections in cyclic covers -/

public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace ProCGroups.ProC

local instance compactActualCyclicKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (π : P →ₜ* Γ) :
    CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

local instance compactActualCyclicOpen
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] (H : OpenSubgroup P) : CompactSpace (H : Subgroup P) :=
  H.isClosed.isClosedEmbedding_subtypeVal.compactSpace

/-- Exact comparison of the images of the actual subgroup intersections.
The quotiented base groups compare their images, which suffices to choose
matching elements in the two original intersections. -/
theorem originalCyclicArithmeticComparison_actualSubgroup_images
    (p : ℕ) [Fact p.Prime]
    {P Q Γ C : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    [CommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ)
    (χ : ArithmeticProPMetabelianQuotient p πP →ₜ* C)
    (ψ : ArithmeticProPMetabelianQuotient p πQ →ₜ* C)
    (Φ : ArithmeticProPMetabelianQuotient p πP ≃ₜ* ArithmeticProPMetabelianQuotient p πQ)
    (a : C ≃* C) (hχ : ∀ x, ψ (Φ x) = a (χ x))
    (hΦ : ∀ x, arithmeticProPMetabelianProjection p πQ (Φ x) =
      arithmeticProPMetabelianProjection p πP x)
    (D₁ : Subgroup P) (D₂ : Subgroup Q)
    (hD : (D₁.map (arithmeticProPMetabelianMk p πP).toMonoidHom).map Φ.toMonoidHom =
      D₂.map (arithmeticProPMetabelianMk p πQ).toMonoidHom) :
    let H₁ : Subgroup P := originalProPMetabelianCyclicCover p πP χ
    let H₂ : Subgroup Q := originalProPMetabelianCyclicCover p πQ ψ
    let π₁ := originalProPMetabelianCyclicBase p πP χ
    let π₂ := originalProPMetabelianCyclicBase p πQ ψ
    let a₁ := (arithmeticFirstMk (arithmeticProPProjection p π₁).toMonoidHom.ker).comp
      (arithmeticProPMk p π₁.toMonoidHom.ker)
    let a₂ := (arithmeticFirstMk (arithmeticProPProjection p π₂).toMonoidHom.ker).comp
      (arithmeticProPMk p π₂.toMonoidHom.ker)
    ((D₁.comap H₁.subtype).map a₁.toMonoidHom).map
        (originalCyclicArithmeticComparison p πP πQ χ ψ Φ a hχ hΦ).toMonoidHom =
      (D₂.comap H₂.subtype).map a₂.toMonoidHom := by
  intro H₁ H₂ π₁ π₂ a₁ a₂
  let m₁ := arithmeticProPMetabelianMk p πP
  let m₂ := arithmeticProPMetabelianMk p πQ
  let β := originalCyclicArithmeticComparison p πP πQ χ ψ Φ a hχ hΦ
  apply le_antisymm
  · rintro z ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hxD : x.val ∈ D₁ := hx
    obtain ⟨y, hy, hmatch⟩ := hD.le ⟨m₁ x.val, ⟨x.val, hxD, rfl⟩, rfl⟩
    have hmatch' : m₂ y = Φ (m₁ x.val) := hmatch
    have hyH : y ∈ H₂ := by
      change ψ (m₂ y) = 1
      have hxH : χ (m₁ x.val) = 1 := x.property
      exact (congrArg ψ hmatch').trans ((hχ _).trans ((congrArg a hxH).trans a.map_one))
    let y' : H₂ := ⟨y, hyH⟩
    have hquot := originalCyclicArithmeticComparison_apply_mk_of_match
      p πP πQ χ ψ Φ a hχ hΦ x y' hmatch'.symm
    exact ⟨y', hy, hquot.symm⟩
  · rintro z ⟨y, hy, rfl⟩
    have hyD : y.val ∈ D₂ := hy
    obtain ⟨_, ⟨x, hx, rfl⟩, hmatch⟩ := hD.ge ⟨y.val, hyD, rfl⟩
    have hmatch' : Φ (m₁ x) = m₂ y.val := hmatch
    have hxH : x ∈ H₁ := by
      change χ (m₁ x) = 1
      apply a.injective
      exact (hχ _).symm.trans ((congrArg ψ hmatch').trans (y.property.trans a.map_one.symm))
    let x' : H₁ := ⟨x, hxH⟩
    have hquot := originalCyclicArithmeticComparison_apply_mk_of_match
      p πP πQ χ ψ Φ a hχ hΦ x' y hmatch'
    exact ⟨a₁ x', ⟨x', hx, rfl⟩, hquot⟩

/-- Conjugating a decomposition subgroup with full arithmetic image can
always use an element in the geometric kernel. -/
theorem exists_geometricConjugator_of_surjectiveDecomposition
    {P Γ : Type*} [Group P] [Group Γ] (π : P →* Γ) (D : Subgroup P)
    (hD : Function.Surjective (π.comp D.subtype)) (g : P) :
    ∃ c : P, π c = 1 ∧
      D.map (MulAut.conj c).toMonoidHom = D.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨d, hd⟩ := hD (π g)⁻¹
  refine ⟨g * d.val, (π.map_mul g d.val).trans ?_, ?_⟩
  · exact (congrArg (fun z => π g * z) hd).trans (mul_inv_cancel _)
  · have he : (MulAut.conj (g * d.val)).toMonoidHom =
        (MulAut.conj g).toMonoidHom.comp (MulAut.conj d.val).toMonoidHom := by
      apply MonoidHom.ext
      intro x
      change (g * d.val) * x * (g * d.val)⁻¹ = g * (d.val * x * d.val⁻¹) * g⁻¹
      simp only [mul_inv_rev, mul_assoc]
    have hfix : D.map (MulAut.conj d.val).toMonoidHom = D :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (D.le_normalizer d.property)
    rw [he, ← Subgroup.map_map, hfix]

end ProCGroups.ProC
