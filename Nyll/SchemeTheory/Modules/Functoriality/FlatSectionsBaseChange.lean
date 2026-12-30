/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Flat.Basic
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.IsTensorProduct
import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs

/-! Global sections of an invertible module under flat affine base change. -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.SectionsBaseChange
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

/-- Global sections of an invertible module commute with flat affine base change. -/
theorem IsInvertible.exists_tensorProduct_linearEquiv_sections_pullback_of_flat
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S'] [Module.Flat S S']
    {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) [QuasiCompact f] [IsSeparated f]
    (f' : X' ⟶ Spec (CommRingCat.of S')) (c : X' ⟶ X)
    (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) :
    let : Algebra S Γ(X, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom.toAlgebra
    let : Module S Γ(M, ⊤) := Module.compHom _ (algebraMap S Γ(X, ⊤))
    let : Algebra S' Γ(X', ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of S')).inv ≫
      f'.appTop).hom.toAlgebra
    let : Module S' Γ((Scheme.Modules.pullback c).obj M, ⊤) := Module.compHom _ (algebraMap S'
      Γ(X', ⊤))
    ∃ β : S' ⊗[S] Γ(M, ⊤) ≃ₗ[S'] Γ((Scheme.Modules.pullback c).obj M, ⊤),
      ∀ s : Γ(M, ⊤), β (1 ⊗ₜ s) = (((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app
        M).app ⊤) s := by
  intro algTop modTop algTop' modTop'
  let A := CommRingCat.of S
  let A' := CommRingCat.of S'
  let i : A ⟶ A' := CommRingCat.ofHom (algebraMap S S')
  let q := Spec.map i
  let R := Γ(Spec A, ⊤)
  let R' := Γ(Spec A', ⊤)
  let N := (Scheme.Modules.pullback c).obj M
  have : Flat q := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : M.IsQuasicoherent := M.isQuasicoherent_of_locallyTrivial hM.exists_trivialization
  let : Algebra S R := (Scheme.ΓSpecIso A).inv.hom.toAlgebra
  let : Algebra S' R' := (Scheme.ΓSpecIso A').inv.hom.toAlgebra
  let : Algebra R R' := baseAlgebra q
  let : Algebra S R' := (i ≫ (Scheme.ΓSpecIso A').inv).hom.toAlgebra
  have hq : q.appLE ⊤ ⊤ (le_preimage_top q ⊤) = q.appTop :=
    Scheme.Hom.appLE_preimage_self q ⊤
  have hcomm : i ≫ (Scheme.ΓSpecIso A').inv =
      (Scheme.ΓSpecIso A).inv ≫ q.appLE ⊤ ⊤ (le_preimage_top q ⊤) := by
    rw [hq]
    exact Scheme.ΓSpecIso_inv_naturality i
  have : IsScalarTower S S' R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower S R R' :=
    IsScalarTower.of_algebraMap_eq fun a => ConcreteCategory.congr_hom hcomm a
  have : Algebra.IsPushout S S' R R' := CommRingCat.isPushout_iff_isPushout.mp <| by
    change IsPushout i (Scheme.ΓSpecIso A).inv (Scheme.ΓSpecIso A').inv
      (q.appLE ⊤ ⊤ (le_preimage_top q ⊤))
    exact IsPushout.of_vert_isIso ⟨hcomm⟩
  let : Module R Γ(M, ⊤) := baseModule f M ⊤
  let : Module R' Γ(N, ⊤) := baseModule f' N ⊤
  have : IsScalarTower S R Γ(M, ⊤) := IsScalarTower.of_algebraMap_smul fun a x => by
    have hf : f.appLE ⊤ ⊤ (le_preimage_top f ⊤) = f.appTop :=
      Scheme.Hom.appLE_preimage_self f ⊤
    change (f.appLE ⊤ ⊤ (le_preimage_top f ⊤)).hom ((Scheme.ΓSpecIso A).inv.hom a) • x =
      f.appTop ((Scheme.ΓSpecIso A).inv.hom a) • x
    rw [hf]
  have : IsScalarTower S' R' Γ(N, ⊤) := IsScalarTower.of_algebraMap_smul fun a x => by
    have hf' : f'.appLE ⊤ ⊤ (le_preimage_top f' ⊤) = f'.appTop :=
      Scheme.Hom.appLE_preimage_self f' ⊤
    change (f'.appLE ⊤ ⊤ (le_preimage_top f' ⊤)).hom ((Scheme.ΓSpecIso A').inv.hom a) • x =
      f'.appTop ((Scheme.ΓSpecIso A').inv.hom a) • x
    rw [hf']
  obtain ⟨e, he⟩ := exists_linearEquiv_sections_baseChange hc M
  let d := Algebra.IsPushout.cancelBaseChange S S' R R' Γ(M, ⊤)
  refine ⟨d.symm.trans (e.restrictScalars S'), fun s => ?_⟩
  change e (d.symm (1 ⊗ₜ s)) = _
  rw [Algebra.IsPushout.cancelBaseChange_symm_tmul, map_one, he, one_smul,
    pullbackSectionsHom_top]
  rfl

end AlgebraicGeometry.Scheme.Modules
