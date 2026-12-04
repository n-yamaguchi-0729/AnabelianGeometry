module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.ConstantCoverProPMetabelian
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedRetainedCyclicCover
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.CyclicCoverActualPeripheralImages

/-! # The arithmetic comparison on the original pointed cyclic covers -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open EtaleFundamentalGroups

namespace ProCGroups.ProC

universe u v

local instance compactNativeCyclicKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (π : P →ₜ* Γ) :
    CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

local instance compactNativeCyclicOpen
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] (H : OpenSubgroup P) : CompactSpace (H : Subgroup P) :=
  H.isClosed.isClosedEmbedding_subtypeVal.compactSpace

/-- The first geometric pro-p arithmetic projection on the original group. -/
def arithmeticProPFirstMk
    (p : ℕ) [Fact p.Prime] {P Γ : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    P →ₜ* ArithmeticFirstQuotient (arithmeticProPProjection p q).toMonoidHom.ker :=
  (arithmeticFirstMk (arithmeticProPProjection p q).toMonoidHom.ker).comp
    (arithmeticProPMk p q.toMonoidHom.ker)

/-- The original arithmetic label is retained by the first projection. -/
theorem arithmeticProPFirstMk_projection
    (p : ℕ) [Fact p.Prime] {P Γ : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) (x : P) :
    arithmeticFirstProjection (arithmeticProPProjection p q) (arithmeticProPFirstMk p q x) =
      q x := rfl

/-- A pointed marked equivalence preserves the actual geometrically abelian
quotient and the representatives of the original fundamental group. -/
theorem exists_arithmeticProPFirstEquiv_of_marked
    (p : ℕ) [Fact p.Prime] {P Q : Type u} {Γ : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (q₁ : P →ₜ* Γ) (q₂ : Q →ₜ* Γ) (E : P ≃ₜ* Q) (hE : ∀ x, q₂ (E x) = q₁ x) :
    ∃ F : ArithmeticFirstQuotient (arithmeticProPProjection p q₁).toMonoidHom.ker ≃ₜ*
        ArithmeticFirstQuotient (arithmeticProPProjection p q₂).toMonoidHom.ker,
      (∀ x, F (arithmeticProPFirstMk p q₁ x) = arithmeticProPFirstMk p q₂ (E x)) ∧
      ∀ x, arithmeticFirstProjection (arithmeticProPProjection p q₂) (F x) =
        arithmeticFirstProjection (arithmeticProPProjection p q₁) x := by
  let z₁ := arithmeticProPProjection p q₁
  let z₂ := arithmeticProPProjection p q₂
  let E₀ := QuotientGroup.congrₜ (arithmeticProPKernel p q₁.toMonoidHom.ker)
    (arithmeticProPKernel p q₂.toMonoidHom.ker) E
    (arithmeticProPKernel_map_eq_of_baseEmbedding p E q₁ q₂ (ContinuousMonoidHom.id Γ)
      Function.injective_id hE)
  let e := ContinuousMonoidHom.toContinuousMonoidHom E₀
  have he (x) : z₂ (e x) = z₁ x := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticProPKernel p q₁.toMonoidHom.ker) x
    exact hE y
  have hk : e.toMonoidHom.ker ≤ arithmeticFirstKernel z₁.toMonoidHom.ker := by
    rw [(e.toMonoidHom.ker_eq_bot_iff).mpr E₀.injective]
    exact bot_le
  let e₁ := retainedArithmeticFirstEquiv z₁ z₂ e E₀.surjective he hk
  exact ⟨e₁, fun x => retainedArithmeticFirstEquiv_apply_mk z₁ z₂ e
    E₀.surjective he hk (arithmeticProPMk p q₁.toMonoidHom.ker x),
    retainedArithmeticFirstEquiv_over_base z₁ z₂ e E₀.surjective he hk⟩

/-- The fixed lifts of the two original cyclic covers determine a marked first
arithmetic comparison. It carries the images of the actual corresponding
cover inertia and decomposition, using their exact intersection identities. -/
theorem exists_cyclicCoverNativeFirstComparison
    (p : ℕ) [Fact p.Prime]
    {P V : Type u} {Q W : Type v} {Γ C : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [CompactSpace W] [T2Space W]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    [CommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ)
    (χ : ArithmeticProPMetabelianQuotient p πP →ₜ* C)
    (ψ : ArithmeticProPMetabelianQuotient p πQ →ₜ* C)
    (Φ : ArithmeticProPMetabelianQuotient p πP ≃ₜ* ArithmeticProPMetabelianQuotient p πQ)
    (a : C ≃* C) (hχ : ∀ x, ψ (Φ x) = a (χ x))
    (hΦ : ∀ x, arithmeticProPMetabelianProjection p πQ (Φ x) =
      arithmeticProPMetabelianProjection p πP x)
    (qV : V →ₜ* Γ) (qW : W →ₜ* Γ)
    (E₁ : V ≃ₜ* (originalProPMetabelianCyclicCover p πP χ : Subgroup P))
    (E₂ : W ≃ₜ* (originalProPMetabelianCyclicCover p πQ ψ : Subgroup Q))
    (h₁ : ∀ x, πP (E₁ x).val = qV x) (h₂ : ∀ x, πQ (E₂ x).val = qW x) :
    let H₁ : Subgroup P := originalProPMetabelianCyclicCover p πP χ
    let H₂ : Subgroup Q := originalProPMetabelianCyclicCover p πQ ψ
    let i₁ := H₁.subtype.comp E₁.toMonoidHom
    let i₂ := H₂.subtype.comp E₂.toMonoidHom
    let b₁ := arithmeticProPFirstMk p qV
    let b₂ := arithmeticProPFirstMk p qW
    ∃ β : ArithmeticFirstQuotient (arithmeticProPProjection p qV).toMonoidHom.ker ≃ₜ*
        ArithmeticFirstQuotient (arithmeticProPProjection p qW).toMonoidHom.ker,
      (∀ x, arithmeticFirstProjection (arithmeticProPProjection p qW) (β x) =
        arithmeticFirstProjection (arithmeticProPProjection p qV) x) ∧
      (∀ x y, Φ (arithmeticProPMetabelianMk p πP (i₁ x)) =
          arithmeticProPMetabelianMk p πQ (i₂ y) → β (b₁ x) = b₂ y) ∧
      ∀ (D₁ : Subgroup P) (D₂ : Subgroup Q) (L₁ : Subgroup V) (L₂ : Subgroup W),
        (D₁.map (arithmeticProPMetabelianMk p πP).toMonoidHom).map Φ.toMonoidHom =
          D₂.map (arithmeticProPMetabelianMk p πQ).toMonoidHom →
        L₁.map i₁ = D₁ ⊓ i₁.range → L₂.map i₂ = D₂ ⊓ i₂.range →
        ((L₁.map b₁.toMonoidHom).map β.toMonoidHom) = L₂.map b₂.toMonoidHom := by
  intro H₁ H₂ i₁ i₂ b₁ b₂
  let π₁ := originalProPMetabelianCyclicBase p πP χ
  let π₂ := originalProPMetabelianCyclicBase p πQ ψ
  let a₁ := arithmeticProPFirstMk p π₁
  let a₂ := arithmeticProPFirstMk p π₂
  obtain ⟨B₁, hB₁, hlabel₁⟩ := exists_arithmeticProPFirstEquiv_of_marked p qV π₁ E₁ h₁
  obtain ⟨B₂, hB₂, hlabel₂⟩ := exists_arithmeticProPFirstEquiv_of_marked p qW π₂ E₂ h₂
  let F := originalCyclicArithmeticComparison p πP πQ χ ψ Φ a hχ hΦ
  let β := B₁.trans (F.trans B₂.symm)
  refine ⟨β, ?_, ?_, ?_⟩
  · intro x
    exact (hlabel₂ (β x)).symm.trans
      ((congrArg (arithmeticFirstProjection (arithmeticProPProjection p π₂))
        (B₂.apply_symm_apply (F (B₁ x)))).trans
          ((originalCyclicArithmeticComparison_over_base p πP πQ χ ψ Φ a hχ hΦ (B₁ x)).trans
            (hlabel₁ x)))
  · intro x y hxy
    apply B₂.injective
    have hmid : F (a₁ (E₁ x)) = a₂ (E₂ y) :=
      originalCyclicArithmeticComparison_apply_mk_of_match p πP πQ χ ψ Φ a hχ hΦ (E₁ x) (E₂ y) hxy
    exact (B₂.apply_symm_apply (F (B₁ (b₁ x)))).trans
      ((congrArg F (hB₁ x)).trans (hmid.trans (hB₂ y).symm))
  intro D₁ D₂ L₁ L₂ hD hL₁ hL₂
  have hNative₁ := pointedCover_groupEquiv_map_of_intersection H₁ D₁ i₁ E₁ (fun _ => rfl) L₁ hL₁
  have hNative₂ := pointedCover_groupEquiv_map_of_intersection H₂ D₂ i₂ E₂ (fun _ => rfl) L₂ hL₂
  have hb₁ : B₁.toMonoidHom.comp b₁.toMonoidHom = a₁.toMonoidHom.comp E₁.toMonoidHom :=
    MonoidHom.ext hB₁
  have hb₂ : B₂.toMonoidHom.comp b₂.toMonoidHom = a₂.toMonoidHom.comp E₂.toMonoidHom :=
    MonoidHom.ext hB₂
  have hLeft : (L₁.map b₁.toMonoidHom).map B₁.toMonoidHom =
      (D₁.comap H₁.subtype).map a₁.toMonoidHom := by
    rw [Subgroup.map_map, hb₁, ← Subgroup.map_map, hNative₁]
  have hRight : (L₂.map b₂.toMonoidHom).map B₂.toMonoidHom =
      (D₂.comap H₂.subtype).map a₂.toMonoidHom := by
    rw [Subgroup.map_map, hb₂, ← Subgroup.map_map, hNative₂]
  have hCov := originalCyclicArithmeticComparison_actualSubgroup_images
    p πP πQ χ ψ Φ a hχ hΦ D₁ D₂ hD
  have hc : B₂.toMonoidHom.comp β.toMonoidHom = F.toMonoidHom.comp B₁.toMonoidHom :=
    MonoidHom.ext (fun x => B₂.apply_symm_apply (F (B₁ x)))
  apply Subgroup.map_injective (f := B₂.toMonoidHom) B₂.injective
  rw [Subgroup.map_map, hc, ← Subgroup.map_map, hLeft, hRight]
  exact hCov

/-- The first quotient comparison expressed using the two original pointed
inclusions, independently of their subgroup presentations. -/
def CyclicCoverFirstComparison
    (p : ℕ) [Fact p.Prime]
    {P V : Type u} {Q W : Type v} {Γ : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [CompactSpace W] [T2Space W]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ)
    (Φ : ArithmeticProPMetabelianQuotient p πP ≃ₜ* ArithmeticProPMetabelianQuotient p πQ)
    (qV : V →ₜ* Γ) (qW : W →ₜ* Γ) (i₁ : V →* P) (i₂ : W →* Q) : Prop :=
  let m₁ := arithmeticProPMetabelianMk p πP
  let m₂ := arithmeticProPMetabelianMk p πQ
  let b₁ := arithmeticProPFirstMk p qV
  let b₂ := arithmeticProPFirstMk p qW
  ∃ β : ArithmeticFirstQuotient (arithmeticProPProjection p qV).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (arithmeticProPProjection p qW).toMonoidHom.ker,
    (∀ x, arithmeticFirstProjection (arithmeticProPProjection p qW) (β x) =
      arithmeticFirstProjection (arithmeticProPProjection p qV) x) ∧
    (∀ x y, Φ (m₁ (i₁ x)) = m₂ (i₂ y) → β (b₁ x) = b₂ y) ∧
    ∀ (D₁ : Subgroup P) (D₂ : Subgroup Q) (L₁ : Subgroup V) (L₂ : Subgroup W),
      (D₁.map m₁.toMonoidHom).map Φ.toMonoidHom = D₂.map m₂.toMonoidHom →
      L₁.map i₁ = D₁ ⊓ i₁.range → L₂.map i₂ = D₂ ⊓ i₂.range →
      (L₁.map b₁.toMonoidHom).map β.toMonoidHom = L₂.map b₂.toMonoidHom

theorem exists_cyclicCoverFirstComparison_of_inclusions
    (p : ℕ) [Fact p.Prime]
    {P V : Type u} {Q W : Type v} {Γ C : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [CompactSpace W] [T2Space W]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    [CommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ)
    (χ : ArithmeticProPMetabelianQuotient p πP →ₜ* C)
    (ψ : ArithmeticProPMetabelianQuotient p πQ →ₜ* C)
    (Φ : ArithmeticProPMetabelianQuotient p πP ≃ₜ* ArithmeticProPMetabelianQuotient p πQ)
    (a : C ≃* C) (hχ : ∀ x, ψ (Φ x) = a (χ x))
    (hΦ : ∀ x, arithmeticProPMetabelianProjection p πQ (Φ x) =
      arithmeticProPMetabelianProjection p πP x)
    (qV : V →ₜ* Γ) (qW : W →ₜ* Γ)
    (E₁ : V ≃ₜ* (originalProPMetabelianCyclicCover p πP χ : Subgroup P))
    (E₂ : W ≃ₜ* (originalProPMetabelianCyclicCover p πQ ψ : Subgroup Q))
    (h₁ : ∀ x, πP (E₁ x).val = qV x) (h₂ : ∀ x, πQ (E₂ x).val = qW x)
    (i₁ : V →* P) (i₂ : W →* Q)
    (hi₁ : ∀ x, (E₁ x).val = i₁ x) (hi₂ : ∀ x, (E₂ x).val = i₂ x) :
    CyclicCoverFirstComparison p πP πQ Φ qV qW i₁ i₂ := by
  let H₁ : Subgroup P := originalProPMetabelianCyclicCover p πP χ
  let H₂ : Subgroup Q := originalProPMetabelianCyclicCover p πQ ψ
  have hI₁ : H₁.subtype.comp E₁.toMonoidHom = i₁ := MonoidHom.ext hi₁
  have hI₂ : H₂.subtype.comp E₂.toMonoidHom = i₂ := MonoidHom.ext hi₂
  rw [← hI₁, ← hI₂]
  exact exists_cyclicCoverNativeFirstComparison p πP πQ χ ψ Φ a hχ hΦ qV qW E₁ E₂ h₁ h₂

end ProCGroups.ProC
