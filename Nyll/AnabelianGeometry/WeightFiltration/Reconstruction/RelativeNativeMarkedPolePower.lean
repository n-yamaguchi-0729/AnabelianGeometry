/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedPoleRiemannRoch
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ChosenPlaceMarkedResidueSections
public import Nyll.SchemeTheory.Morphisms.AffineChartPullback

/-! # The marked pole ideal on the original Cartesian models -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors

namespace AnabelianGeometry.WeightFiltration

/-- On a chosen Cartesian model, the inverse image of the marked pole ideal
is the power of the actual marked section ideal. The model may be written
with either pullback order. -/
theorem markedPolePower_comap_of_cartesianSection
    {S B X Y : Scheme} (c : X ⟶ B) [IsSeparated c] (d : Y ⟶ S)
    (b : S ⟶ B) (p : Y ⟶ X) (hCart : IsPullback p d c b)
    (m : B ⟶ X) (n : S ⟶ Y) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _)
    (hMark : n ≫ p = b ≫ m) (N : ℕ) :
    (m.ker ^ N).comap p = n.ker ^ N := by
  have hId : IsClosedImmersion (m ≫ c) := by rw [hm]; infer_instance
  let : IsClosedImmersion m := IsClosedImmersion.of_comp m c
  have hWhole : IsPullback (n ≫ d) b b (m ≫ c) := by
    rw [hm, hn]
    exact IsPullback.of_id_fst
  have hSect : IsPullback n b p m := hWhole.of_right hMark hCart.flip
  have hBase : m.ker.comap p = n.ker := by
    calc
      _ = (pullback.fst p m).ker := (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion m p).symm
      _ = (hSect.isoPullback.hom ≫ pullback.fst p m).ker :=
        (Scheme.Hom.ker_comp_of_isIso hSect.isoPullback.hom (pullback.fst p m)).symm
      _ = _ := congrArg Scheme.Hom.ker hSect.isoPullback_hom_fst
  induction N with
  | zero => simp only [pow_zero, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.comap_top]
  | succ N ih => rw [pow_succ, pow_succ, Stacks.IdealSheaf.comap_mul, ih, hBase]

/-- The map of native single-pole chart sections induced by the chosen
residue map uses the literal coefficients and the original open. -/
theorem exists_nativeMarkedChartSpecialization
    {A k : Type} [CommRing A] [Field k] [Algebra A k]
    {X : Scheme} (c : X ⟶ Spec (.of A)) [IsSeparated c]
    (m : Spec (.of A) ⟶ X) (hm : m ≫ c = 𝟙 _) (N : ℕ) :
    let s := Spec.algebraMap A k
    let Xₛ := pullback s c
    let d := pullback.fst s c
    let P := pullback.snd s c
    let n := chosenPlaceResidueSection s c m hm
    let O := (m.ker ^ N).supportComplement
    let Oₛ := (n.ker ^ N).supportComplement
    let _ : Algebra A Γ(X, O) := algebraOfHom c O
    let _ : Algebra k Γ(Xₛ, Oₛ) := algebraOfHom d Oₛ
    let _ : Algebra A Γ(Xₛ, Oₛ) :=
      ((algebraMap k Γ(Xₛ, Oₛ)).comp (algebraMap A k)).toAlgebra
    ∃ (h : Oₛ ≤ P ⁻¹ᵁ O) (f : Γ(X, O) →ₐ[A] Γ(Xₛ, Oₛ)),
      ∀ z, f z = P.appLE O Oₛ h z := by
  intro s Xₛ d P n O Oₛ algA algk algAk
  have hn := chosenPlaceResidueSection_projections s c m hm
  have hPower : (m.ker ^ N).comap P = n.ker ^ N :=
    markedPolePower_comap_of_cartesianSection c d s P (IsPullback.of_hasPullback s c).flip
      m n hm hn.1 hn.2.1 N
  let h : Oₛ ≤ P ⁻¹ᵁ O := markedPoleComplement_baseChange_le P hPower
  let f := affineChartPullbackAlgHom c d P (pullback.condition (f := s) (g := c)).symm O Oₛ h
  exact ⟨h, f, fun _ => rfl⟩

end AnabelianGeometry.WeightFiltration
