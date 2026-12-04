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

open AlgebraicCurves.Models.Proofs.PointDivisorFoldPullback.K6H8.Tw
open Scheme.IdealSheafData

universe u

private theorem nonempty_signedCartierProductIso {Y : Scheme.{u}}
    (d : List (Y.IdealSheafData × Y.IdealSheafData))
    (h : ∀ p ∈ d, p.1.IsInvertible ∧ p.2.IsInvertible) :
    let J := (d.map Prod.fst).prod
    let K := (d.map Prod.snd).prod
    J.IsInvertible ∧ K.IsInvertible ∧
      Nonempty (d.foldr (fun p M ↦ (p.1.invModule ⊗ p.2.module) ⊗ M)
        (𝟙_ Y.Modules) ≅ J.invModule ⊗ K.module) := by
  induction d with
  | nil =>
    change (1 : Y.IdealSheafData).IsInvertible ∧ (1 : Y.IdealSheafData).IsInvertible ∧
      Nonempty (𝟙_ Y.Modules ≅
        (1 : Y.IdealSheafData).invModule ⊗ (1 : Y.IdealSheafData).module)
    rw [one_eq_top]
    exact ⟨isInvertible_top, isInvertible_top,
      ⟨(nonempty_pf_top_top_iso (Y := Y)).some.symm⟩⟩
  | cons p d ih =>
    obtain ⟨hI, hL⟩ := h p List.mem_cons_self
    obtain ⟨hJ, hK, ⟨e⟩⟩ := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    obtain ⟨eMul⟩ := nonempty_pf_mul_iso hI hJ hL hK
    exact ⟨hI.mul hJ, hL.mul hK, ⟨(Iso.refl _ ⊗ᵢ e) ≪≫ eMul.symm⟩⟩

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
      let J := (d.map (fun p => (RelEffCartierDiv.ofPoint c p.1.1 p.1.2).I)).prod
      let K := (d.map (fun p => (RelEffCartierDiv.ofPoint c p.2.1 p.2.2).I)).prod
      J.IsInvertible ∧ K.IsInvertible ∧
        ∃ L : RigidifiedLineBundle c ε t, FibrewiseAlgEquivZero L ∧
          Nonempty (L.L.tensorPow n ≅ J.invModule ⊗ K.module) := by
  intro t d J K
  let Y := pullback c t
  let factors (p : SchemeHomOver t c × SchemeHomOver t c) : Y.IdealSheafData × Y.IdealSheafData :=
    ((RelEffCartierDiv.ofPoint c p.1.1 p.1.2).I, (RelEffCartierDiv.ofPoint c p.2.1 p.2.2).I)
  have hInv (q : Y.IdealSheafData × Y.IdealSheafData) (hq : q ∈ d.map factors) :
      q.1.IsInvertible ∧ q.2.IsInvertible := by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hq
    exact ⟨(RelEffCartierDiv.ofPoint c p.1.1 p.1.2).isInvertible_I,
      (RelEffCartierDiv.ofPoint c p.2.1 p.2.2).isInvertible_I⟩
  obtain ⟨hJ, hK, ⟨eProd⟩⟩ := nonempty_signedCartierProductIso (d.map factors) hInv
  simp only [List.foldr_map, List.map_map] at eProd
  simp only [List.map_map] at hJ hK
  obtain ⟨L, hL, ⟨α⟩⟩ := h.exists_tensorRoot_horizontalPointDifferences n hn d
  exact ⟨hJ, hK, L, hL, ⟨α ≪≫ eProd⟩⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
