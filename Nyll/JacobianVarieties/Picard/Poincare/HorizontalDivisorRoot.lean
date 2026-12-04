/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Poincare.ClosedFiberPicardRoot
public import Nyll.JacobianVarieties.Picard.Poincare.PoincarePointDifferencePullback
public import Nyll.JacobianVarieties.Picard.GeometricallyConnected
public import Nyll.SchemeTheory.LocalGeometry.Points
public import Nyll.SchemeTheory.Pi1.FiniteEtale.Geometry

/-! # Tensor roots of degree-zero horizontal divisors over a Henselian base -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

universe u

open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs in
open RelativeGroupLaw_schemeNsmul_comp_eq_comp_schemeNsmul_of_hom.S17Glue in
/-- The actual Picard-zero bundle admits a tensor root over the original
Henselian domain when the exponent is invertible and the residue field is algebraically closed. -/
theorem exists_tensorRoot_of_fibrewiseAlgEquivZero
    {R : Type u} [CommRing R] [IsDomain R] [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    (n : ℕ) (hn : IsUnit (n : R))
    (M : RigidifiedLineBundle c ε (𝟙 (Spec (.of R)))) (hM : FibrewiseAlgEquivZero M) :
    ∃ L : RigidifiedLineBundle c ε (𝟙 (Spec (.of R))),
      FibrewiseAlgEquivZero L ∧ Nonempty (L.L.tensorPow n ≅ M.L) := by
  let t := 𝟙 (Spec (.of R))
  let G := h.relativeGroupLaw (P := algEquivZeroGroupCut c ε)
  have hc : G.IsCommutative := h.relativeGroupLaw_isCommutative (P := algEquivZeroGroupCut c ε)
  let x := h.classify t M hM
  let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let : GeometricallyConnected D.toBase :=
    geometricallyConnected_of_representsRelSubPic_algEquivZeroCut R c ε D h
  let : ConnectedSpace (Spec (.of R)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  let : ConnectedSpace D.P := GeometricallyConnected.connectedSpace D.toBase D.toBase.isOpenMap
  let : IsFiniteEtale (G.schemeNsmul n) := G.isFiniteEtale_schemeNsmul_of_isUnit hc n hn
  let : Surjective (G.schemeNsmul n) := IsFiniteEtale.surjective _
  obtain ⟨a, ha⟩ := exists_comp_eq_of_surjective_of_locallyOfFiniteType_of_isAlgClosed
    (G.schemeNsmul n) (s ≫ x.1)
  obtain ⟨y, hy, _⟩ := G.exists_division_section_of_prescribed_residue hc n hn x a ha
  let : Group (SchemeHomOver t D.toBase) := G.pointGroup t
  have hyPower : y ^ n = x := by
    rw [G.pointGroup_pow_eq_nsmul t y n]
    exact Subtype.ext ((nsmul_coe_eq_comp_schemeNsmul G n y).trans hy)
  obtain ⟨e⟩ := h.nonempty_poincare_pullbackAlong_pow_iso_tensorPow
    (P := algEquivZeroGroupCut c ε) t y n
  rw [hyPower] at e
  have hL : FibrewiseAlgEquivZero (h.poincare.pullbackAlong y) :=
    (show FibrewiseAlgEquivZero h.poincare from h.poincare_mem).pullback y
  exact ⟨h.poincare.pullbackAlong y, hL, ⟨e.symm ≪≫ (h.classify_spec t M hM).some⟩⟩

/-- A balanced horizontal divisor, presented as a list of differences of
actual sections, has a tensor root on the relative curve. -/
theorem exists_tensorRoot_horizontalPointDifferences
    {R : Type u} [CommRing R] [IsDomain R] [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    (n : ℕ) (hn : IsUnit (n : R)) :
    let t := 𝟙 (Spec (.of R))
    ∀ d : List (SchemeHomOver t c × SchemeHomOver t c),
      let line := d.foldr (fun p M ↦
        ((RelEffCartierDiv.ofPoint c p.1.1 p.1.2).lineBundle ⊗
          (RelEffCartierDiv.ofPoint c p.2.1 p.2.2).idealModule) ⊗ M)
        (𝟙_ (pullback c t).Modules)
      ∃ L : RigidifiedLineBundle c ε t,
        FibrewiseAlgEquivZero L ∧ Nonempty (L.L.tensorPow n ≅ line) := by
  intro t d
  let factor (p : SchemeHomOver t c × SchemeHomOver t c) : (pullback c t).Modules :=
    (RelEffCartierDiv.ofPoint c p.1.1 p.1.2).lineBundle ⊗
      (RelEffCartierDiv.ofPoint c p.2.1 p.2.2).idealModule
  let B (l : List (SchemeHomOver t c × SchemeHomOver t c)) : (pullback c t).Modules :=
    l.foldr (fun p M ↦ factor p ⊗ M) (𝟙_ (pullback c t).Modules)
  have hB (l : List (SchemeHomOver t c × SchemeHomOver t c)) :
      ∃ M : RigidifiedLineBundle c ε t, FibrewiseAlgEquivZero M ∧ Nonempty (M.L ≅ B l) := by
    induction l with
    | nil => exact ⟨.unit t, fibrewiseAlgEquivZero_unit t, ⟨Iso.refl _⟩⟩
    | cons p l ih =>
      obtain ⟨M, hM, ⟨eM⟩⟩ := ih
      obtain ⟨x, ⟨ex⟩⟩ :=
        h.exists_poincare_pullback_iso_points_difference_of_isLocalRing c ε t p.1 p.2
      let A := h.poincare.pullbackAlong x
      have hA : FibrewiseAlgEquivZero A :=
        (show FibrewiseAlgEquivZero h.poincare from h.poincare_mem).pullback x
      exact ⟨A.tensor M, hA.tensor hM, ⟨ex ⊗ᵢ eM⟩⟩
  obtain ⟨M, hM, ⟨eM⟩⟩ := hB d
  obtain ⟨L, hL, ⟨eL⟩⟩ := h.exists_tensorRoot_of_fibrewiseAlgEquivZero n hn M hM
  exact ⟨L, hL, ⟨eL ≪≫ eM⟩⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
