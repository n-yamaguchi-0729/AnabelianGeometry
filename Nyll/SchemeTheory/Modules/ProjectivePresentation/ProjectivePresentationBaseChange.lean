/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationCharts
public import Nyll.SchemeTheory.ProjectiveSpace.BaseChange
public import Nyll.SchemeTheory.ProjectiveSpace.StandardChartsBaseChange
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafHomogeneousRatios

/-! # Changing coefficients of a projective presentation -/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules.ProjPresentation

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {X : Scheme.{u}}
    {M : X.Modules} {N : ℕ} {f : X ⟶ Spec (.of R)} (d : M.ProjPresentation f N)

local notation "𝒜R" => MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R
local notation "𝒜A" => MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A

/-- The ratio equation survives restriction and equality of projective maps. -/
theorem ratioOn {v : X ⟶ Proj 𝒜R} (e : v = d.toProj) (i j : Fin (N + 1))
    {V : X.Opens} (k : V ≤ v ⁻¹ᵁ ProjSpace.standardOpen R N i) :
    v.appLE _ V k (ProjSpace.coordinateRatioSection R N i j) •
      M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (d.σ i) =
        M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (d.σ j) := by
  subst v
  exact restrict_ratio k _ (d.σ i) (d.σ j) (d.app_ratio_smul i j)

/-- Changing coefficients does not require a cartesian square on X.
Only the chosen lift to the new projective space enters this step. -/
noncomputable def overLift {g : X ⟶ Spec (.of A)} (v : X ⟶ Proj 𝒜A)
    (over : v ≫ ProjSpace.π A N = g) (e : v ≫ ProjSpace.map R A N = d.toProj) :
    M.ProjPresentation g N where
  σ := d.σ
  toProj := v
  toProj_π := over
  frame i W k := by
    apply d.frame
    rw [← e, Scheme.Hom.comp_preimage, ProjSpace.map_preimage_basicOpen_X]
    exact k
  app_ratio_smul i j := by
    let U := ProjSpace.standardOpen A N i
    change v.app U (ProjSpace.coordinateRatioSection A N i j) • _ = _
    rw [← ProjSpace.coordinateRatioSection_baseChange R A N i j, Scheme.Hom.app_eq_appLE,
      ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
    exact d.ratioOn e i j _

end

theorem exists_baseChange_of_isPullback
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {X X' : Scheme.{u}}
    {f : X ⟶ Spec (.of R)} {f' : X' ⟶ Spec (.of A)} {p : X' ⟶ X}
    (sq : IsPullback p f' f (Spec.map (CommRingCat.ofHom (algebraMap R A))))
    {M : X.Modules} {N : ℕ} (𝔓 : M.ProjPresentation f N) :
    ∃ 𝔓' : ((Scheme.Modules.pullback p).obj M).ProjPresentation f' N,
      (∀ i, 𝔓'.σ i =
        (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app ⊤) (𝔓.σ i)) ∧
      𝔓'.toProj ≫ ProjSpace.map R A N = p ≫ 𝔓.toProj ∧
      IsPullback p 𝔓'.toProj 𝔓.toProj (ProjSpace.map R A N) := by
  let D := 𝔓.pullAlong p
  let t := ProjSpace.isPullback_map R A N
  have lower : D.toProj ≫ ProjSpace.π R N =
      f' ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) := D.toProj_π.trans sq.w
  let v := t.lift D.toProj f' lower
  have left : v ≫ ProjSpace.map R A N = D.toProj := t.lift_fst _ _ _
  have bottom : v ≫ ProjSpace.π A N = f' := t.lift_snd _ _ _
  refine ⟨D.overLift v bottom left, fun _ => rfl, left, ?_⟩
  change IsPullback p v 𝔓.toProj (ProjSpace.map R A N)
  refine IsPullback.of_bot ?_ left.symm t
  rw [bottom, 𝔓.toProj_π]
  exact sq

end AlgebraicGeometry.Scheme.Modules.ProjPresentation
