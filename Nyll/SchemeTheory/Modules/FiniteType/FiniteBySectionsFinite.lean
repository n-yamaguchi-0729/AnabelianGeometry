/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationCharts
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import StacksFrontier.AlgebraicGeometry.QuasiAffineSource.Basic

/-! # A finite presentation by sections of the trivial bundle

For a trivial bundle the frame opens are principal opens of global
functions. They make the source quasi-affine, and the map to the
spectrum of global sections has closed image by properness.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
  {n : ℕ} (d : ProjPresentation (SheafOfModules.unit X.ringCatSheaf : X.Modules) f n)

private theorem principalChart (i : Fin (n + 1)) :
    X.basicOpen (show Γ(X, ⊤) from d.σ i) = d.chartOpen i := by
  let a : Γ(X, ⊤) := d.σ i
  apply le_antisymm
  · apply d.le_chartOpen
    intro V h j
    have u : IsUnit (X.presheaf.map (homOfLE h).op a) := by
      have e := ConcreteCategory.congr_hom (X.presheaf.map_comp
        (homOfLE (X.basicOpen_le a)).op (homOfLE j).op) a
      exact (congrArg IsUnit e).mpr ((RingedSpace.isUnit_res_basicOpen X.toRingedSpace a).map
        (X.presheaf.map (homOfLE j).op).hom)
    exact IsUnit.isUnit_iff_mulRight_bijective.mp u
  · have u : IsUnit (X.presheaf.map (homOfLE (le_top : d.chartOpen i ≤ ⊤)).op a) :=
      IsUnit.isUnit_iff_mulRight_bijective.mpr (d.frame i _ le_rfl)
    have e := X.basicOpen_of_isUnit u
    rw [Scheme.basicOpen_res] at e
    exact e.ge.trans inf_le_right

theorem FiniteBySections.isFinite_of_unit (f : X ⟶ Spec (.of R))
    (h𝒪 : FiniteBySections (SheafOfModules.unit X.ringCatSheaf : X.Modules) f) :
    IsFinite f := by
  obtain ⟨n, p, hp⟩ := h𝒪
  have : IsProper f := p.toProj_π ▸ (inferInstance : IsProper (p.toProj ≫ ProjSpace.π R n))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : X.IsQuasiAffine := by
    refine Stacks.QuasiAffineSource.isQuasiAffine_of_forall_exists_isQuasiAffine_basicOpen X ?_
    intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (p.chartOpen_cover.ge (show x ∈ ⊤ from trivial))
    refine ⟨p.σ i, ?_⟩
    rw [principalChart p i]
    have : IsAffine (p.chartOpen i).toScheme :=
      (Proj.isAffineOpen_basicOpen _ (MvPolynomial.X i)
        (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one R n i) one_pos).preimage p.toProj
    exact ⟨inferInstance, hi⟩
  have : IsProper (X.toSpecΓ ≫ Spec.map f.appTop) := by
    rw [← Scheme.toSpecΓ_naturality]
    infer_instance
  have : IsProper X.toSpecΓ := IsProper.of_comp _ (Spec.map f.appTop)
  have : IsClosedImmersion X.toSpecΓ :=
    IsClosedImmersion.of_isPreimmersion _ X.toSpecΓ.isClosedMap.isClosed_range
  have : IsAffine X := isAffine_of_isAffineHom X.toSpecΓ
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry.Scheme.Modules
