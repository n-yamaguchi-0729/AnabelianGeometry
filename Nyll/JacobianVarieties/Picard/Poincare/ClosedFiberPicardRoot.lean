/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.HenselianDivisionLift
public import Nyll.JacobianVarieties.Picard.Poincare.PicardRepresentabilityPoincarePullbackPowIsoTensorPow
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerComparison
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawSchemeNsmulCompEqCompSchemeNsmul

/-! # Lifting Picard-zero roots from the closed fibre -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

universe u

private theorem nonempty_pullbackAlong_nsmul_iso_tensorPow
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x : SchemeHomOver t D.toBase) (n : ℕ) :
    let G := h.relativeGroupLaw (P := algEquivZeroGroupCut c ε)
    Nonempty ((h.poincare.pullbackAlong (G.nsmul t n x)).L ≅
      (h.poincare.pullbackAlong x).L.tensorPow n) := by
  intro G
  let : Group (SchemeHomOver t D.toBase) := G.pointGroup t
  rw [← G.pointGroup_pow_eq_nsmul t x n]
  exact h.nonempty_poincare_pullbackAlong_pow_iso_tensorPow
    (P := algEquivZeroGroupCut c ε) t x n

open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs in
open RelativeGroupLaw_schemeNsmul_comp_eq_comp_schemeNsmul_of_hom.S17Glue in
/-- An invertible-order tensor root on the closed fibre of a Picard-zero bundle lifts
to the original family, with the same underlying bundle on the closed fibre. -/
theorem exists_tensorRoot_of_prescribed_closedFiber
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    (n : ℕ) (hn : IsUnit (n : R))
    (M : RigidifiedLineBundle c ε (𝟙 (Spec (.of R)))) (hM : FibrewiseAlgEquivZero M) :
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let ρ : SchemeHomOver s (𝟙 (Spec (.of R))) := ⟨s, Category.comp_id s⟩
    ∀ (N : RigidifiedLineBundle c ε s), FibrewiseAlgEquivZero N →
      Nonempty (N.L.tensorPow n ≅ (M.pullbackAlong ρ).L) →
      ∃ L : RigidifiedLineBundle c ε (𝟙 (Spec (.of R))),
        FibrewiseAlgEquivZero L ∧
          Nonempty (L.L.tensorPow n ≅ M.L) ∧ Nonempty ((L.pullbackAlong ρ).L ≅ N.L) := by
  intro s ρ N hN hroot
  let t := 𝟙 (Spec (.of R))
  let G := h.relativeGroupLaw (P := algEquivZeroGroupCut c ε)
  have hc : G.IsCommutative := h.relativeGroupLaw_isCommutative (P := algEquivZeroGroupCut c ε)
  let x := h.classify t M hM
  let a := h.classify s N hN
  have hx := h.classify_spec t M hM
  have ha := h.classify_spec s N hN
  have haPower : G.nsmul s n a = schemeHomOverComp ρ.1 ρ.2 x := by
    apply h.ext_of_iso
    obtain ⟨ePow⟩ := h.nonempty_pullbackAlong_nsmul_iso_tensorPow s a n
    obtain ⟨eA⟩ := ha
    obtain ⟨eR⟩ := hroot
    obtain ⟨eX⟩ := hx
    exact ⟨ePow ≪≫ Scheme.Modules.tensorPowMapIso eA n ≪≫ eR ≪≫
      ((Scheme.Modules.pullback _).mapIso eX).symm ≪≫
      h.poincare.pullbackAlongPullbackAlongIso x ρ⟩
  have haMul : a.1 ≫ G.schemeNsmul n = s ≫ x.1 := by
    rw [← nsmul_coe_eq_comp_schemeNsmul G n a, haPower]
    rfl
  obtain ⟨y, hy, hya⟩ := G.exists_division_section_of_prescribed_residue hc n hn x a.1 haMul
  have hyPower : G.nsmul t n y = x := Subtype.ext
    ((nsmul_coe_eq_comp_schemeNsmul G n y).trans hy)
  have hySpecial : schemeHomOverComp ρ.1 ρ.2 y = a := Subtype.ext hya
  refine ⟨h.poincare.pullbackAlong y, (show FibrewiseAlgEquivZero h.poincare from
    h.poincare_mem).pullback y, ?_, ?_⟩
  · obtain ⟨e⟩ := h.nonempty_pullbackAlong_nsmul_iso_tensorPow t y n
    rw [hyPower] at e
    exact ⟨e.symm ≪≫ hx.some⟩
  · have e := h.poincare.pullbackAlongPullbackAlongIso y ρ
    change ((h.poincare.pullbackAlong y).pullbackAlong ρ).L ≅
      (h.poincare.pullbackAlong (schemeHomOverComp ρ.1 ρ.2 y)).L at e
    rw [hySpecial] at e
    exact ⟨e ≪≫ ha.some⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
