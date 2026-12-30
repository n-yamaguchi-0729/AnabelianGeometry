/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Poincare.HorizontalDivisorRoot
public import Nyll.AlgebraicCurves.Models.Points.PullbackFoldrOfPointPowIsoFoldrOfPointPointPlaceSymm

/-! # Horizontal tensor roots expressed by a pair of actual Cartier ideals -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open Scheme.IdealSheafData

universe u

/-- The balanced relative root can be expressed as the quotient of two
actual horizontal Cartier ideals, with their positive factors available
for the native sections on the punctured curve. -/
theorem exists_tensorRoot_horizontalPointProducts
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
      let J := (d.map (fun p => (RelEffCartierDiv.ofPoint c p.1.val p.1.property).I)).prod
      let K := (d.map (fun p => (RelEffCartierDiv.ofPoint c p.2.val p.2.property).I)).prod
      J.IsInvertible ∧ K.IsInvertible ∧
        ∃ L : RigidifiedLineBundle c ε t, FibrewiseAlgEquivZero L ∧
          Nonempty (L.L.tensorPow n ≅ J.invModule ⊗ K.module) := by
  intro t d J K
  let Y := pullback c t
  let factors (p : SchemeHomOver t c × SchemeHomOver t c) : Y.IdealSheafData × Y.IdealSheafData :=
    ((RelEffCartierDiv.ofPoint c p.1.val p.1.property).I,
      (RelEffCartierDiv.ofPoint c p.2.val p.2.property).I)
  have hInv (q : Y.IdealSheafData × Y.IdealSheafData) (hq : q ∈ d.map factors) :
      q.1.IsInvertible ∧ q.2.IsInvertible := by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hq
    exact ⟨(RelEffCartierDiv.ofPoint c p.1.val p.1.property).isInvertible_I,
      (RelEffCartierDiv.ofPoint c p.2.val p.2.property).isInvertible_I⟩
  obtain ⟨hJ, hK, ⟨eProd⟩⟩ := signedProductIso Prod.fst Prod.snd
    (fun p M => (p.1.invModule ⊗ p.2.module) ⊗ M) (fun _ _ => Iso.refl _) (d.map factors) hInv
  simp only [List.foldr_map, List.map_map] at eProd
  simp only [List.map_map] at hJ hK
  obtain ⟨L, hL, ⟨α⟩⟩ := h.exists_tensorRoot_horizontalPointDifferences n hn d
  exact ⟨hJ, hK, L, hL, ⟨α ≪≫ eProd⟩⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
