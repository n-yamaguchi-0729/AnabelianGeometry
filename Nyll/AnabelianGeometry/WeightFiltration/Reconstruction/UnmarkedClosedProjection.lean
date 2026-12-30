/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeSpecializationSourceIso
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteClosedFiberFundamentalGroup

/-! # The reversed closed fibre projection of a proper complete model -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale IsLocalRing

namespace AnabelianGeometry.WeightFiltration

universe u

/-- With the residue coefficient as the first leg of the pullback, the
closed projection still gives the actual pointed group equivalence. -/
theorem exists_properComplete_closedProjectionEquiv
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R]
    {C : Scheme.{u}} (f : C ⟶ Spec (.of R)) [IsProper f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] :
    let s := Spec.map (CommRingCat.ofHom (residue R))
    let b := pullback.snd s f
    ∀ [ConnectedSpace (pullback s f : Scheme)] (y : Spec (.of Ω) ⟶ pullback s f),
      ∃ B : π₁ᵉᵗ(y) ≃ₜ* π₁ᵉᵗ(y ≫ b), ∀ v, B v = fundamentalGroupHom b y v := by
  intro s b hConn y
  let J := pullbackSymmetry s f
  let a := pullback.fst f s
  have h : b = J.hom ≫ a := (pullbackSymmetry_hom_comp_fst s f).symm
  let t := Iso.refl (fiber (y ≫ b))
  let t' := relativePathOfSourceIso J b a h y (y ≫ b) t
  let A := namedModelPointedGroupEquiv J y (y ≫ J.hom) rfl
  let E := fundamentalGroupEquivProperCompleteClosedFiber R f (y ≫ J.hom)
  let B := ((A.trans E).trans (continuousConjAut t')).trans (continuousConjAut t).symm
  refine ⟨B, fun v => ?_⟩
  have hv : continuousConjAut t' (E (A v)) =
      continuousConjAut t (fundamentalGroupHom b y v) :=
    DFunLike.congr_fun (relativeHom_comp_sourceIso J b a h y (y ≫ b) t) v
  change (continuousConjAut t).symm (continuousConjAut t' (E (A v))) = _
  rw [hv, ContinuousMulEquiv.symm_apply_apply]

end AnabelianGeometry.WeightFiltration
