/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Modules.Quasicoherent.TildePullback
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.TensorProduct.Basic
public import Nyll.SchemeTheory.Modules.Quasicoherent.TildeLocalization
public import Nyll.SchemeTheory.Modules.Quasicoherent.IsoBaseChangeSectionsIsoFromTildeGamma

public import Nyll.SchemeTheory.Modules.Quasicoherent.DirectImageAlgebraQuasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.IsTensorProduct
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Nyll.SchemeTheory.Modules.Functoriality.AffineSectionsBaseChange
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange

/-!
# Extended sections of a locally trivial module

On an affine open and its affine base change, extending the section module gives
the sections of the pulled-back locally trivial module.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

/-- The Stacks base change theorem on a chart of an arbitrary cartesian square. -/
theorem sections_of_cartesian_square
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {X Y : Scheme.{u}}
    (c : X ⟶ Spec (.of R)) (d : Y ⟶ Spec (.of A)) (p : Y ⟶ X)
    (square : IsPullback p d c (Scheme.TwoAffineOpenCover.specMap R A))
    (M : X.Modules) [M.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U) :
    let := Scheme.TwoAffineOpenCover.moduleSectionsOfHom c M U
    let := Scheme.TwoAffineOpenCover.moduleSectionsOfHom d ((Scheme.Modules.pullback p).obj M)
      (p ⁻¹ᵁ U)
    ∃ e : A ⊗[R] Γ(M, U) ≃ₗ[A] Γ((Scheme.Modules.pullback p).obj M, p ⁻¹ᵁ U),
      ∀ m, e (1 ⊗ₜ[R] m) =
        (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app U).hom m := by
  have hAlg : (algebraMap R A).toAlgebra = ‹Algebra R A› :=
    Algebra.algebra_ext _ _ fun _ => rfl
  generalize hφ : algebraMap R A = φ at hAlg
  have hp : IsPullback p d c (Spec.map (CommRingCat.ofHom φ)) := by
    rw [← hφ]
    exact square
  clear square hφ
  cases hAlg
  let : Algebra R A := φ.toAlgebra
  let hBase := Stacks.Cech.baseRingHom_comp_app φ c d p hp
  let : Module R Γ(M, U) := Stacks.Cech.sectionsModule c M U
  let : Module A Γ((Scheme.Modules.pullback p).obj M, p ⁻¹ᵁ U) :=
    Stacks.Cech.sectionsModule d ((Scheme.Modules.pullback p).obj M) (p ⁻¹ᵁ U)
  let : Module R Γ((Scheme.Modules.pullback p).obj M, p ⁻¹ᵁ U) :=
    Stacks.Cech.baseSectionsModule p M φ d (p ⁻¹ᵁ U)
  let : IsScalarTower R A Γ((Scheme.Modules.pullback p).obj M, p ⁻¹ᵁ U) :=
    Stacks.Cech.isScalarTowerBaseSections p M φ d (p ⁻¹ᵁ U)
  have hbc := Stacks.Cech.isBaseChange_pullbackSectionsBaseₗ p M φ c d hBase hU
    (Stacks.Cech.isAffineOpen_preimage_of_isPullback φ c d p hp hU)
    (Stacks.Cech.isPushout_baseRingHom φ c d p hp hU)
  refine ⟨hbc.equiv, fun m => ?_⟩
  change hbc.equiv ((1 : A) ⊗ₜ[R] m) = Stacks.Cech.pullbackSections p M U m
  rw [IsBaseChange.equiv_tmul, one_smul]
  rfl

/-- Sections of a locally trivial module over an affine open commute with scalar extension.
The equivalence sends tensors with first factor one to the pullback on sections. -/
theorem exists_linearEquiv_sections_baseChange_of_locallyTrivial
    {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R)) (M : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (U : X.Opens) (hU : IsAffineOpen U) (A : Type u) [CommRing A] [Algebra R A] :
    let := Scheme.TwoAffineOpenCover.moduleSectionsOfHom c M U
    let := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
      (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A))
      ((Scheme.Modules.pullback (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A))).obj
          M)
      ((Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A)) ⁻¹ᵁ U)
    ∃ e : A ⊗[R] Γ(M, U) ≃ₗ[A]
        Γ((Scheme.Modules.pullback (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R
            A))).obj M,
          (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A)) ⁻¹ᵁ U),
      ∀ m : Γ(M, U), e ((1 : A) ⊗ₜ[R] m) =
        (((Scheme.Modules.pullbackPushforwardAdjunction
          (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A))).unit.app M).app U).hom m
              := by
  have : M.IsQuasicoherent := M.isQuasicoherent_of_locallyTrivial htriv
  exact sections_of_cartesian_square c _ _
    (IsPullback.of_hasPullback c (Scheme.TwoAffineOpenCover.specMap R A)) M U hU

/-- A closed immersion has affine inverse images, so the affine comparison
also describes its pullback on the given chart. -/
theorem exists_linearEquiv_sections_pullback_of_isClosedImmersion_of_locallyTrivial
    {X Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i] (M : X.Modules)
    (htriv : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (U : X.Opens) (hU : IsAffineOpen U) :
    let : Algebra Γ(X, U) Γ(Y, i ⁻¹ᵁ U) := (i.app U).hom.toAlgebra
    ∃ e : Γ(Y, i ⁻¹ᵁ U) ⊗[Γ(X, U)] Γ(M, U) ≃ₗ[Γ(Y, i ⁻¹ᵁ U)] Γ((Scheme.Modules.pullback i).obj M, i
      ⁻¹ᵁ U),
      ∀ m : Γ(M, U), e (1 ⊗ₜ m) = (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        M).app U).hom m :=
  IsInvertible.exists_baseChange_sections_linearEquiv_pullback i ⟨htriv⟩ U hU (hU.preimage i)

end AlgebraicGeometry.Scheme.Modules
