module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.OriginalCyclicArithmeticComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.MetabelianOuterSchemeIsomorphism

/-! # Peripheral subgroups under the original cyclic-cover arithmetic map -/

public section

noncomputable section

open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace ProCGroups.ProC

local instance compactCyclicPeripheralKernel
    {G H : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [T2Space H] (q : G →ₜ* H) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

local instance compactCyclicPeripheralCover
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (H : OpenSubgroup G) : CompactSpace (H : Subgroup G) :=
  H.isClosed.isClosedEmbedding_subtypeVal.compactSpace

variable (p : ℕ) [Fact p.Prime]
    {P Q Γ C E : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    [CommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [CommGroup E] [TopologicalSpace E] [DiscreteTopology E]
    (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ)
    (χ : ArithmeticProPMetabelianQuotient p πP →ₜ* C)
    (ψ : ArithmeticProPMetabelianQuotient p πQ →ₜ* E)
    (Φ : ArithmeticProPMetabelianQuotient p πP ≃ₜ* ArithmeticProPMetabelianQuotient p πQ)
    (a : C ≃* E) (hχ : ∀ x, ψ (Φ x) = a (χ x))
    (hΦ : ∀ x, arithmeticProPMetabelianProjection p πQ (Φ x) =
      arithmeticProPMetabelianProjection p πP x)

/-- A representative in the original full cyclic covering group gives the
same marked abelian class as any matched original representative selected
by the given map of the base metabelian groups. -/
theorem originalCyclicArithmeticComparison_apply_mk_of_match
    (x : (originalProPMetabelianCyclicCover p πP χ : Subgroup P))
    (y : (originalProPMetabelianCyclicCover p πQ ψ : Subgroup Q))
    (h : Φ (arithmeticProPMetabelianMk p πP x.val) = arithmeticProPMetabelianMk p πQ y.val) :
    let π₁ := originalProPMetabelianCyclicBase p πP χ
    let π₂ := originalProPMetabelianCyclicBase p πQ ψ
    originalCyclicArithmeticComparison p πP πQ χ ψ Φ a hχ hΦ
      (arithmeticFirstMk (arithmeticProPProjection p π₁).toMonoidHom.ker
        (arithmeticProPMk p π₁.toMonoidHom.ker x)) =
      arithmeticFirstMk (arithmeticProPProjection p π₂).toMonoidHom.ker
        (arithmeticProPMk p π₂.toMonoidHom.ker y) := by
  intro π₁ π₂
  let eP := originalProPMetabelianCyclicAbelianEquiv p πP χ
  let eQ := originalProPMetabelianCyclicAbelianEquiv p πQ ψ
  let rP := arithmeticProPMetabelianProjection p πP
  let rQ := arithmeticProPMetabelianProjection p πQ
  let eH := cyclicCharacterCoverFirstEquiv rP rQ χ ψ Φ a hχ hΦ
  let kP := arithmeticMetabelianCoverMap (arithmeticProPProjection p πP) (cyclicCharacterKernel χ)
    (arithmeticProPCoverMap p πP
      (arithmeticMetabelianCoverPreimage (arithmeticProPProjection p πP) (cyclicCharacterKernel χ))
      x)
  let kQ := arithmeticMetabelianCoverMap (arithmeticProPProjection p πQ) (cyclicCharacterKernel ψ)
    (arithmeticProPCoverMap p πQ
      (arithmeticMetabelianCoverPreimage (arithmeticProPProjection p πQ) (cyclicCharacterKernel ψ))
      y)
  have hh : cyclicCharacterKernelEquiv χ ψ Φ a hχ kP = kQ := Subtype.ext h
  apply eQ.injective
  change eQ (eQ.symm (eH (eP _))) = eQ _
  have hP := originalProPMetabelianCyclicAbelianEquiv_apply_mk p πP χ x
  have hQ := originalProPMetabelianCyclicAbelianEquiv_apply_mk p πQ ψ y
  let mkQ := arithmeticFirstMk (cyclicCharacterCoverBase rQ ψ).toMonoidHom.ker
  exact (eQ.apply_symm_apply _).trans ((congrArg eH hP).trans
    ((cyclicCharacterCoverFirstEquiv_apply_mk rP rQ χ ψ Φ a hχ hΦ kP).trans
      ((congrArg mkQ hh).trans hQ.symm)))

/-- Taking inverse images of corresponding retained peripheral subgroups in
the two original cyclic covering groups, and then projecting, gives matching
subgroups in the actual cover arithmetic abelian quotients. -/
theorem originalCyclicArithmeticComparison_subgroup_preimages
    (D₁ : Subgroup (ArithmeticProPMetabelianQuotient p πP))
    (D₂ : Subgroup (ArithmeticProPMetabelianQuotient p πQ))
    (hD : D₁.map Φ.toMonoidHom = D₂) :
    let H₁ : Subgroup P := originalProPMetabelianCyclicCover p πP χ
    let H₂ : Subgroup Q := originalProPMetabelianCyclicCover p πQ ψ
    let π₁ := originalProPMetabelianCyclicBase p πP χ
    let π₂ := originalProPMetabelianCyclicBase p πQ ψ
    let m₁ := arithmeticProPMetabelianMk p πP
    let m₂ := arithmeticProPMetabelianMk p πQ
    let a₁ := (arithmeticFirstMk (arithmeticProPProjection p π₁).toMonoidHom.ker).comp
      (arithmeticProPMk p π₁.toMonoidHom.ker)
    let a₂ := (arithmeticFirstMk (arithmeticProPProjection p π₂).toMonoidHom.ker).comp
      (arithmeticProPMk p π₂.toMonoidHom.ker)
    ((D₁.comap (m₁.toMonoidHom.comp H₁.subtype)).map a₁.toMonoidHom).map
        (originalCyclicArithmeticComparison p πP πQ χ ψ Φ a hχ hΦ).toMonoidHom =
      (D₂.comap (m₂.toMonoidHom.comp H₂.subtype)).map a₂.toMonoidHom := by
  intro H₁ H₂ π₁ π₂ m₁ m₂ a₁ a₂
  let β := originalCyclicArithmeticComparison p πP πQ χ ψ Φ a hχ hΦ
  apply le_antisymm
  · rintro z ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := arithmeticProPMetabelianMk_surjective p πQ (Φ (m₁ x.val))
    have hyH : y ∈ H₂ := by
      change ψ (m₂ y) = 1
      have hxH : χ (m₁ x.val) = 1 := x.property
      rw [hy, hχ, hxH, map_one]
    let y' : H₂ := ⟨y, hyH⟩
    have hyD : m₂ y ∈ D₂ := by
      rw [hy, ← hD]
      exact ⟨m₁ x.val, hx, rfl⟩
    exact ⟨y', hyD, (originalCyclicArithmeticComparison_apply_mk_of_match
      p πP πQ χ ψ Φ a hχ hΦ x y' hy.symm).symm⟩
  · rintro z ⟨y, hy, rfl⟩
    have hmem : m₂ y.val ∈ D₂ := hy
    obtain ⟨w, hw, hwy⟩ := hD.ge hmem
    obtain ⟨x, hx⟩ := arithmeticProPMetabelianMk_surjective p πP w
    have he : Φ (m₁ x) = m₂ y.val := (congrArg Φ hx).trans hwy
    have hxH : x ∈ H₁ := by
      change χ (m₁ x) = 1
      apply a.injective
      rw [← hχ, he, map_one]
      exact y.property
    let x' : H₁ := ⟨x, hxH⟩
    have hxD : m₁ x ∈ D₁ := hx.symm ▸ hw
    exact ⟨a₁ x', ⟨x', hxD, rfl⟩,
      originalCyclicArithmeticComparison_apply_mk_of_match p πP πQ χ ψ Φ a hχ hΦ x' y he⟩

private theorem comap_then_map_conj
    {A B S : Type*} [Group A] [Group B] [Group S]
    (f : A →* B) (m : A →* S) (D : Subgroup B) (g : A) :
    ((D.map (MulAut.conj (f g)).toMonoidHom).comap f).map m =
      ((D.comap f).map m).map (MulAut.conj (m g)).toMonoidHom := by
  have hD : (D.map (MulAut.conj (f g)).toMonoidHom).comap f =
      (D.comap f).map (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.map_equiv_eq_comap_symm', Subgroup.map_equiv_eq_comap_symm']
    ext a
    change (MulAut.conj (f g)).symm (f a) ∈ D ↔ f ((MulAut.conj g).symm a) ∈ D
    rw [MulAut.conj_symm_apply, MulAut.conj_symm_apply, map_mul, map_mul, map_inv]
  rw [hD, Subgroup.map_map, Subgroup.map_map]
  apply congrArg (fun n => (D.comap f).map n)
  apply MonoidHom.ext
  intro a
  change m (g * a * g⁻¹) = m g * m a * (m g)⁻¹
  rw [map_mul, map_mul, map_inv]

/-- The peripheral subgroup comparison retains the actual conjugator in the
cyclic cover and its actual image in the geometrically abelian quotient. -/
theorem originalCyclicArithmeticComparison_subgroup_preimages_conjugate
    (D₁ : Subgroup (ArithmeticProPMetabelianQuotient p πP))
    (D₂ : Subgroup (ArithmeticProPMetabelianQuotient p πQ))
    (g : (originalProPMetabelianCyclicCover p πQ ψ : Subgroup Q))
    (hD : D₁.map Φ.toMonoidHom =
      D₂.map (MulAut.conj (arithmeticProPMetabelianMk p πQ g.val)).toMonoidHom) :
    let H₁ : Subgroup P := originalProPMetabelianCyclicCover p πP χ
    let H₂ : Subgroup Q := originalProPMetabelianCyclicCover p πQ ψ
    let π₁ := originalProPMetabelianCyclicBase p πP χ
    let π₂ := originalProPMetabelianCyclicBase p πQ ψ
    let m₁ := arithmeticProPMetabelianMk p πP
    let m₂ := arithmeticProPMetabelianMk p πQ
    let a₁ := (arithmeticFirstMk (arithmeticProPProjection p π₁).toMonoidHom.ker).comp
      (arithmeticProPMk p π₁.toMonoidHom.ker)
    let a₂ := (arithmeticFirstMk (arithmeticProPProjection p π₂).toMonoidHom.ker).comp
      (arithmeticProPMk p π₂.toMonoidHom.ker)
    ((D₁.comap (m₁.toMonoidHom.comp H₁.subtype)).map a₁.toMonoidHom).map
        (originalCyclicArithmeticComparison p πP πQ χ ψ Φ a hχ hΦ).toMonoidHom =
      ((D₂.comap (m₂.toMonoidHom.comp H₂.subtype)).map a₂.toMonoidHom).map
        (MulAut.conj (a₂ g)).toMonoidHom := by
  intro H₁ H₂ π₁ π₂ m₁ m₂ a₁ a₂
  let D := D₂.map (MulAut.conj (m₂ g.val)).toMonoidHom
  let f := m₂.toMonoidHom.comp H₂.subtype
  have h := originalCyclicArithmeticComparison_subgroup_preimages
    p πP πQ χ ψ Φ a hχ hΦ D₁ D hD
  exact h.trans (comap_then_map_conj f a₂.toMonoidHom D₂ g)

end ProCGroups.ProC
