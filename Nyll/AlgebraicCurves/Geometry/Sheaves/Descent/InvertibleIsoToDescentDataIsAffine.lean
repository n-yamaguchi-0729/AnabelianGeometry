/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Quasicoherent.TildePullback
public import Nyll.SchemeTheory.Descent.AlgebraDescentCofaces
public import Nyll.SchemeTheory.Descent.ModuleFaithfullyFlatSubmoduleIsBaseChange
public import Nyll.SchemeTheory.Modules.Quasicoherent.TildeLocalization
public import Nyll.AlgebraicCurves.Geometry.Projective.ModulesInvertibleTilde
public import Nyll.AlgebraicCurves.Geometry.Projective.ModulesProjectiveSections
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.FinrankBaseChangeSectionsEqOne
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.InvertibleModules

public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback
public import Nyll.SchemeTheory.Modules.Quasicoherent.QuasicoherentPullback
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Descent.ToDescentDataMapBijectiveUnit
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.FpqcEffectiveUnconditional
import StacksFrontier.AlgebraicGeometry.PullbackSections.Affine

/-! # Effective descent of lines over an affine base -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Bicategory

namespace AlgebraicGeometry.Scheme.Modules

theorem transportLine {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (line : IsInvertible M) : IsInvertible N := by
  constructor
  intro x
  obtain ⟨V, hx, trivialization⟩ := line.exists_trivialization x
  exact ⟨V, hx, trivialization.map fun t => (pullback V.ι).mapIso e.symm ≪≫ t⟩

/-- On a spectrum, read invertibility in the coefficient ring of the affine equivalence. -/
theorem invertibleSpecSections (B : CommRingCat.{u}) (N : (Spec B).Modules)
    (line : IsInvertible N) : Module.Invertible B ((moduleSpecΓFunctor (R := B)).obj N) := by
  let E := (StructureSheaf.globalSectionsIso B).commRingCatIsoToRingEquiv
  let mod : Module Γ(Spec B, ⊤) ((moduleSpecΓFunctor (R := B)).obj N) :=
    show Module Γ(Spec B, ⊤) Γ(N, ⊤) from inferInstance
  have inv : Module.Invertible Γ(Spec B, ⊤) ((moduleSpecΓFunctor (R := B)).obj N) :=
    invertible_affine_sections line ⟨⊤, isAffineOpen_top _⟩
  exact @Module.Invertible.of_ringEquiv B Γ(Spec B, ⊤) _ _ E
    ((moduleSpecΓFunctor (R := B)).obj N) _ mod inv _ (fun _ _ => rfl)

theorem reflectLineSpec {A B : CommRingCat.{u}} (f : A ⟶ B)
    (flat : let : Algebra A B := f.hom.toAlgebra;
      Module.FaithfullyFlat A B)
    (M : (Spec A).Modules) [M.IsQuasicoherent]
    (line : IsInvertible ((pullback (Spec.map f)).obj M)) : IsInvertible M := by
  let : Algebra A B := f.hom.toAlgebra
  have : Module.FaithfullyFlat A B := flat
  let P := (moduleSpecΓFunctor (R := A)).obj M
  let N := (pullback (Spec.map f)).obj M
  let Q := (moduleSpecΓFunctor (R := B)).obj N
  let : Module A Q := Module.compHom Q f.hom
  let : IsScalarTower A B Q := IsScalarTower.of_compHom A B Q
  have : Module.Invertible B Q := invertibleSpecSections B N line
  let e : TensorProduct A B P ≃ₗ[B] Q :=
    (quasicoherentPullbackSectionsIso A B f M).toLinearEquiv
  let η : P →ₗ[A] Q := e.toLinearMap.restrictScalars A ∘ₗ TensorProduct.mk A B P 1
  have bc : IsBaseChange B η := IsBaseChange.of_equiv e fun _ => rfl
  have : Module.Invertible A P := Module.Invertible.of_isBaseChange_of_faithfullyFlat η bc
  have : IsIso M.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ M).mp inferInstance
  exact transportLine (asIso M.fromTildeΓ) (tilde_line P)

/-- Reflection needs no cocycle once a quasicoherent object has been constructed. -/
theorem reflectLineAffine {Y Y' : Scheme.{u}} [IsAffine Y] (q : Y' ⟶ Y)
    [IsAffineHom q] [Flat q] [Surjective q] (M : Y.Modules) [M.IsQuasicoherent]
    (line : IsInvertible ((pullback q).obj M)) : IsInvertible M := by
  have : IsAffine Y' := isAffine_of_isAffineHom q
  let P := (pullback Y.isoSpec.inv).obj M
  have : P.IsQuasicoherent := isQuasicoherent_pullback Y.isoSpec.inv M
  let e : (pullback Y'.isoSpec.inv).obj ((pullback q).obj M) ≅
      (pullback (Spec.map q.appTop)).obj P :=
    (pullbackComp Y'.isoSpec.inv q).app M ≪≫
      pullbackAlongFactorizationIso _ _ _ (Scheme.isoSpec_inv_naturality q) M
  have hP := reflectLineSpec q.appTop
    ((Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine q).mp ⟨inferInstance, inferInstance⟩)
    P (transportLine e (line.pullback _))
  exact transportLine ((pullbackAlongFactorizationIso _ _ _ Y.isoSpec.hom_inv_id M).symm ≪≫
    (pullbackId Y).app M) (hP.pullback Y.isoSpec.hom)

/-- Apply effective descent first. Keep the isomorphism of descent data and its component. -/
theorem descendQuasicoherentLine {Y Y' : Scheme.{u}} (q : Y' ⟶ Y)
    [QuasiCompact q] [Flat q] [Surjective q]
    (D : modulePullbackPseudofunctor.DescentData (fun _ : Unit => q))
    (hD : ∀ i, IsInvertible (D.obj i)) :
    ∃ M : Y.Modules, M.IsQuasicoherent ∧ IsInvertible ((pullback q).obj M) ∧
      Nonempty ((modulePullbackPseudofunctor.toDescentData (fun _ : Unit => q)).obj M ≅ D) := by
  let U : PreZeroHypercover.{0} Y := ⟨Unit, fun _ => Y', fun _ => q⟩
  have cover : U.presieve₀ ∈ Scheme.fpqcPrecoverage Y := by
    have eq : U.presieve₀ = Presieve.singleton q := by
      funext T g
      apply propext
      constructor
      · rintro ⟨i⟩
        exact ⟨⟩
      · rintro ⟨⟩
        exact ⟨()⟩
    rw [eq]
    exact q.singleton_mem_fpqcPrecoverage
  let datum : QuasicoherentDescentData U.f :=
    ⟨D, fun i => (D.obj i).isQuasicoherent_of_locallyTrivial (hD i).exists_trivialization⟩
  obtain ⟨M, ⟨e⟩⟩ := QuasicoherentDescentData.isEffective_fpqcPrecoverage U cover datum
  let E : (modulePullbackPseudofunctor.toDescentData (fun _ : Unit => q)).obj M.obj ≅ D :=
    (ObjectProperty.ι _).mapIso e
  let component : (pullback q).obj M.obj ≅ D.obj () :=
    ⟨E.hom.hom (), E.inv.hom (),
      (Pseudofunctor.DescentData.comp_hom E.hom E.inv ()).symm.trans
        ((congrArg (fun t => Pseudofunctor.DescentData.Hom.hom t ()) E.hom_inv_id).trans
          (Pseudofunctor.DescentData.id_hom _ ())),
      (Pseudofunctor.DescentData.comp_hom E.inv E.hom ()).symm.trans
        ((congrArg (fun t => Pseudofunctor.DescentData.Hom.hom t ()) E.inv_hom_id).trans
          (Pseudofunctor.DescentData.id_hom _ ()))⟩
  exact ⟨M.obj, M.property, transportLine component.symm (hD ()), ⟨E⟩⟩

namespace IsInvertible

theorem exists_iso_toDescentData_of_isAffine_of_isAffineHom_of_flat_of_surjective
    {Y Y' : Scheme.{u}} [IsAffine Y] (q : Y' ⟶ Y) [IsAffineHom q] [Flat q] [Surjective q]
    (D : ((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).DescentData (fun _ : Unit
      => q))
    (hD : ∀ i, Scheme.Modules.IsInvertible (D.obj i)) :
    ∃ L : Y.Modules, Scheme.Modules.IsInvertible L ∧
      Nonempty ((((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).toDescentData
        (fun _ : Unit => q)).obj L ≅ D) := by
  obtain ⟨M, qc, line, e⟩ := descendQuasicoherentLine q D hD
  have : M.IsQuasicoherent := qc
  exact ⟨M, reflectLineAffine q M line, e⟩

end IsInvertible

end AlgebraicGeometry.Scheme.Modules
