/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleIsoMapPullbackRigSectionCompEq
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleUniqueAppEqSmul
public import Mathlib.Util.WithWeakNamespace

/-!
Prove uniqueness of isomorphisms respecting rigidifications when the base-change map on global
sections is surjective.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Picard.Proofs
namespace RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective

universe u

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry
open
  RigidifiedLineBundle_exists_iso_map_pullback_rigSection_comp_eq.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry.RelPicard _root_.NeronModelInfra
with_weak_namespace _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Modules in
with_weak_namespace _root_.AlgebraicGeometry.RelPicard.RigidifiedLineBundle
/-- Rigidification is injective on line bundle isomorphisms when the projection induces a
surjection on global functions. -/
theorem rigSection_mapIso_comp_injective_of_surjective
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (hp : Function.Surjective (pullback.snd c t).appTop)
    (M M' : RigidifiedLineBundle c ε t)
    (α : (Scheme.Modules.pullback (rigSection c t ε)).obj M.L ≅ SheafOfModules.unit T.ringCatSheaf)
    (α' : (Scheme.Modules.pullback (rigSection c t ε)).obj M'.L ≅ SheafOfModules.unit
      T.ringCatSheaf) :
    Function.Injective (fun φ : M.L ≅ M'.L =>
      (Scheme.Modules.pullback (rigSection c t ε)).mapIso φ ≪≫ α') := by
  let σ := rigSection c t ε
  let F := Scheme.Modules.pullback σ
  have hΓ : Function.Injective σ.appTop := by
    have hretract : Function.LeftInverse σ.appTop (pullback.snd c t).appTop :=
      appTop_appTop_of_comp_eq_id _ _ (pullback.lift_snd _ _ _)
    exact (hretract.rightInverse_of_surjective hp).injective
  have hscalar : Function.Injective fun s : Γ(T, ⊤) => smulHom s (F.obj M.L) := by
    intro a b hab
    have h := congrArg (fun k => k ≫ α.hom) hab
    have hcomm (s : Γ(T, ⊤)) :
        smulHom s (F.obj M.L) ≫ α.hom = α.hom ≫ smulHom s (unitModule T) :=
      Stacks.Perfect.FractionClass.smulHom_naturality s (show F.obj M.L ⟶ unitModule T from α.hom)
    have heq := (Iso.cancel_iso_hom_left α _ _).mp
      ((hcomm a).symm.trans (h.trans (hcomm b)))
    have heval := congrArg (fun k => toΓ (Scheme.Modules.Hom.app k ⊤ (unitOne ⊤))) heq
    change resTop a ⊤ * (1 : Γ(T, ⊤)) = resTop b ⊤ * (1 : Γ(T, ⊤)) at heval
    rw [resTop_top, resTop_top] at heval
    simpa only [mul_one] using heval
  have hinj : Function.Injective (F.map : (M.L ⟶ M.L) → _) := by
    intro g h hgh
    obtain ⟨a, ha, -⟩ := Scheme.Modules.IsInvertible.existsUnique_app_eq_smul M.isInvertible g
    obtain ⟨b, hb, -⟩ := Scheme.Modules.IsInvertible.existsUnique_app_eq_smul M.isInvertible h
    have eg : g = smulHom a M.L := by
      ext U x
      exact ha U x
    have eh : h = smulHom b M.L := by
      ext U x
      exact hb U x
    rw [eg, eh]
    have hscalars : σ.appTop a = σ.appTop b := hscalar (by
      simpa only [F, eg, eh, pullback_map_smulHom] using hgh)
    exact congrArg (fun s => smulHom s M.L) (hΓ hscalars)
  intro φ ψ h
  apply Iso.ext
  apply (cancel_mono ψ.inv).mp
  apply hinj
  have hmap := (Iso.cancel_iso_hom_right (F.map φ.hom) (F.map ψ.hom) α').mp
    (congrArg Iso.hom h)
  rw [Functor.map_comp, Functor.map_comp]
  exact congrArg (fun k => k ≫ F.map ψ.inv) hmap

with_weak_namespace _root_.AlgebraicGeometry.RelPicard.RigidifiedLineBundle
theorem iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (hp : Function.Surjective (pullback.snd c t).appTop)
    (M M' : RigidifiedLineBundle c ε t)
    (α : (Scheme.Modules.pullback (rigSection c t ε)).obj M.L ≅ SheafOfModules.unit T.ringCatSheaf)
    (α' : (Scheme.Modules.pullback (rigSection c t ε)).obj M'.L ≅ SheafOfModules.unit
      T.ringCatSheaf)
    (φ ψ : M.L ≅ M'.L)
    (hφ : (Scheme.Modules.pullback (rigSection c t ε)).mapIso φ ≪≫ α' = α)
    (hψ : (Scheme.Modules.pullback (rigSection c t ε)).mapIso ψ ≪≫ α' = α) :
    φ = ψ :=
  RigidifiedLineBundle.rigSection_mapIso_comp_injective_of_surjective R c ε t hp M M' α α'
    (hφ.trans hψ.symm)

end RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective
end AlgebraicCurves.Geometry.Picard.Proofs
end ProofImplementation
