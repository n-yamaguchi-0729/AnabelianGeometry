/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.HomPullbackKerPowInvModuleIso
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # The actual Cartier ideal of a section on a geometric fibre -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_Hom_nonempty_pullback_ker_pow_invModule_iso_of_isIso.AlgebraicGeometry.BCKerGlue

namespace AlgebraicGeometry.RelEffCartierDiv

universe u

/-- The relative mark pulled back along the actual fibre map. -/
def markedSectionOnFibre
    {C S T : Scheme.{u}} (f : C ⟶ S)
    (σ : S ⟶ C) (hσ : σ ≫ f = 𝟙 S) (s : T ⟶ S) : T ⟶ pullback f s :=
  pullback.lift (s ≫ σ) (𝟙 T) (by
    rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])

/-- The same marked section retains its Cartesian comparison with the
original section. -/
theorem markedSectionOnFibre_isPullback
    {C S T : Scheme.{u}} (f : C ⟶ S)
    (σ : S ⟶ C) (hσ : σ ≫ f = 𝟙 S) (s : T ⟶ S) :
    IsPullback (markedSectionOnFibre f σ hσ s) s (pullback.fst f s) σ := by
  let σ' := markedSectionOnFibre f σ hσ s
  have hs' : σ' ≫ pullback.snd f s = 𝟙 T := pullback.lift_snd _ _ _
  have hBig : IsPullback (σ' ≫ pullback.snd f s) s s (σ ≫ f) := by
    rw [hs', hσ]
    exact IsPullback.of_horiz_isIso ⟨by simp only [Category.id_comp, Category.comp_id]⟩
  exact hBig.of_right (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f s).flip

/-- The full ideal of a relative section pulls back to the full kernel of
the same section on the literal base change through the identity product. -/
theorem ofPoint_ideal_comap_toFibre
    {C S T : Scheme.{u}} (f : C ⟶ S)
    [IsSeparated f]
    (σ : S ⟶ C) (hσ : σ ≫ f = 𝟙 S) (s : T ⟶ S) :
    let π₀ := pullback.fst f (𝟙 S)
    let π := pullback.fst f s
    let σ' := markedSectionOnFibre f σ hσ s
    (RelEffCartierDiv.ofPoint f σ hσ).I.comap (π ≫ inv π₀) = σ'.ker := by
  intro π₀ π σ'
  let γ := graphOver f σ hσ
  have hγ : σ ≫ inv π₀ = γ := by
    apply (cancel_mono π₀).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (graphOver_fst f σ hσ).symm
  have hκ : γ.ker.comap (inv π₀) = σ.ker :=
    ker_comap_eq_ker (inv π₀) γ σ hγ
  have hClosed : IsClosedImmersion (σ ≫ f) := by rw [hσ]; infer_instance
  let : IsClosedImmersion σ := IsClosedImmersion.of_comp σ f
  have hPB : IsPullback σ' s π σ := markedSectionOnFibre_isPullback f σ hσ s
  rw [RelEffCartierDiv.ofPoint_I, Scheme.IdealSheafData.comap_comp, hκ]
  calc
    σ.ker.comap π = (pullback.fst π σ).ker :=
      (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion σ π).symm
    _ = (hPB.isoPullback.hom ≫ pullback.fst π σ).ker :=
      (Scheme.Hom.ker_comp_of_isIso hPB.isoPullback.hom (pullback.fst π σ)).symm
    _ = σ'.ker := congrArg Scheme.Hom.ker hPB.isoPullback_hom_fst

end AlgebraicGeometry.RelEffCartierDiv
