/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Nyll.SchemeTheory.Cohomology.Cech.ModuleSheafH0
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleFlat
import StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.CechVanishing
import StacksFrontier.Topology.Sheaves.Cohomology.CechOfSheavesOfModules.ModuleValuedAlternatingComparison

/-!
# Independence of an ordered affine Čech cover

Each cover computes the same derived global sections of a quasi-coherent module.
The cochain comparison preserves the base ring action through restriction of scalars.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange
open AlgebraicGeometry
open Stacks.Cohomology.CechSheaf

universe u

namespace AlgebraicGeometry.OModulePresheaf

section CoverComparison

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R))
  (M : X.Modules) (K : X.OrderedAffineCover)

local notation "F" => Scheme.Modules.toOModulePresheaf π M

private noncomputable def globalSectionAlgebraMap : R →+* Γ(X, (⊤ : X.Opens)) :=
  (π.constToPresheaf.app (op ⊤)).hom
local notation "ρ" => globalSectionAlgebraMap π
local notation "restrictBase" => ModuleCat.restrictScalars ρ
local notation "orderedComplex" => orderedModuleComplex (⊤ : X.Opens) K.U K.iSup_eq_top.symm M

private noncomputable def cochainIso (p : ℕ) :
    (F).cochain K p ≃ₗ[R] ↑((restrictBase).obj ((orderedComplex).X p)) where
  toEquiv := Equiv.refl _
  map_add' _ _ := rfl
  map_smul' r s := by
    funext i
    let x : Γ(M, K.inter i) := s i
    change (π.constToPresheaf.app (op (K.inter i))).hom r • x =
      X.presheaf.map (homOfLE (le_top : K.inter i ≤ ⊤)).op (ρ r) • x
    exact congrArg (fun b : Γ(X, K.inter i) => b • x)
      (congrArg (fun f : CommRingCat.of R ⟶ Γ(X, K.inter i) => f r)
        (π.constToPresheaf.naturality (homOfLE (le_top : K.inter i ≤ ⊤)).op))

private theorem cochainIso_comm (p : ℕ) (x : (F).cochain K p) :
    cochainIso π M K (p + 1) ((F).d K p x) =
      (restrictBase).map ((orderedComplex).d p (p + 1)) (cochainIso π M K p x) := by
  have hd : (orderedComplex).d p (p + 1) = ordModuleDiff (⊤ : X.Opens) K.U K.iSup_eq_top.symm M p :=
    orderedModuleComplex_d (⊤ : X.Opens) K.U K.iSup_eq_top.symm M p
  exact ((congrArg (fun f : (orderedComplex).X p ⟶ (orderedComplex).X (p + 1) =>
    (restrictBase).map f (cochainIso π M K p x)) hd).trans
      (funext fun i => ((F).d_apply K p x i).symm)).symm

private noncomputable def cochainShortComplex (p : ℕ) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom ((F).d K p)) (ModuleCat.ofHom ((F).d K (p + 1)))
    (ModuleCat.hom_ext ((F).d_comp_d K p))

private noncomputable def cochaicochainShortComplexComplexIso (p : ℕ) :
    cochainShortComplex π M K p ≅ ((orderedComplex).sc' p (p + 1) (p + 1 +
      1)).map (restrictBase) := by
  refine ShortComplex.isoMk (cochainIso π M K p).toModuleIso
    (cochainIso π M K (p + 1)).toModuleIso
    (cochainIso π M K (p + 1 + 1)).toModuleIso ?_ ?_
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (restrictBase).map ((orderedComplex).d p (p + 1)) (cochainIso π M K p x) =
      cochainIso π M K (p + 1) ((F).d K p x)
    exact (cochainIso_comm π M K p x).symm
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (restrictBase).map ((orderedComplex).d (p + 1) (p + 1 + 1)) (cochainIso π M K (p +
      1) x) =
      cochainIso π M K (p + 1 + 1) ((F).d K (p + 1) x)
    exact (cochainIso_comm π M K (p + 1) x).symm

private noncomputable def cochaicochainShortComplexComplexHomologyEquiv (p : ℕ) :
    ↑((cochainShortComplex π M K p).homology) ≃ₗ[R] (F).HSucc K p := by
  let S := cochainShortComplex π M K p
  have hr : S.moduleCatToCycles.range =
      (LinearMap.range ((F).d K p)).comap (LinearMap.ker ((F).d K (p + 1))).subtype := by
    ext x
    change (∃ a, S.moduleCatToCycles a = x) ↔
      ∃ a, (F).d K p a = x.val
    exact exists_congr (fun _ => Subtype.ext_iff)
  exact S.moduleCatHomologyIso.toLinearEquiv.trans (Submodule.quotEquivOfEq _ _ hr)

private noncomputable def homologyEquiv (p : ℕ) :
    (F).HSucc K p ≃ₗ[R] ↑((restrictBase).obj ((orderedComplex).homology (p + 1))) :=
  (cochaicochainShortComplexComplexHomologyEquiv π M K p).symm.trans
    (ShortComplex.homologyMapIso (cochaicochainShortComplexComplexIso π M K p) ≪≫
      ((orderedComplex).sc' p (p + 1) (p + 1 + 1)).mapHomologyIso (restrictBase) ≪≫
      (restrictBase).mapIso ((orderedComplex).homologyIsoSc' p (p + 1) (p + 1 + 1)
        (by simp only [CochainComplex.prev_nat_succ])
        (by simp only [CochainComplex.next])).symm).toLinearEquiv


attribute [local instance] HasDerivedCategory.standard

private noncomputable def derivedComparison [IsSeparated π] [M.IsQuasicoherent] (p : ℕ) :
    (orderedComplex).homology p ≅
      (DerivedCategory.Plus.homologyFunctor
        (ModuleCat.{u} (Γ(X, (⊤ : X.Opens)) : Type u)) (p : ℤ)).obj
        ((Stacks.Cohomology.CechDerived.derivedGlobalSectionsFunctor X.ringCatSheaf ⊤).obj M) := by
  have hc := Stacks.Cohomology.Affine.isIso_cechCohomologyToCohomology_of_isAffineOpen X ⊤ K.U
    K.iSup_eq_top.symm (fun _ i => Stacks.Cech.inter_isAffineOpen π K.U K.isAffineOpen i) M p
  exact orderedCechHomologyModuleIso ⊤ K.U K.iSup_eq_top.symm M p ≪≫
    (Stacks.Cohomology.CechVanishing.cechPlusHomologyIso X.ringCatSheaf ⊤ K.U K.iSup_eq_top.symm M
      p).symm ≪≫
    asIso ((Stacks.Cohomology.CechDerived.cechCohomologyToCohomology X.ringCatSheaf
      ⊤ K.U K.iSup_eq_top.symm (p : ℤ)).app M)

end CoverComparison

open _root_.AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

/-- Ordered affine Čech cohomology of a quasi-coherent module is independent of the cover. -/
theorem nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsSeparated π]
    (M : V.Modules) (hq : (toOModulePresheaf π M).IsQuasicoherent)
    (K K' : V.OrderedAffineCover) :
    Nonempty ((toOModulePresheaf π M).H0 K ≃ₗ[R] (toOModulePresheaf π M).H0 K') ∧
      ∀ i : ℕ, Nonempty ((toOModulePresheaf π M).HSucc K i ≃ₗ[R]
        (toOModulePresheaf π M).HSucc K' i) := by
  have : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_of_toOModulePresheaf π M hq
  let h0 (L : V.OrderedAffineCover) := Scheme.Modules.globalSectionsCechH0Equiv π M L
  let e (L : V.OrderedAffineCover) (i : ℕ) :=
    (homologyEquiv π M L i).trans
      ((ModuleCat.restrictScalars (globalSectionAlgebraMap π)).mapIso
        (derivedComparison π M L (i + 1))).toLinearEquiv
  exact ⟨⟨(h0 K).symm.trans (h0 K')⟩, fun i => ⟨(e K i).trans (e K' i).symm⟩⟩

/-- The comparison for the special case of adjoining a last chart. -/
theorem nonempty_cechEquiv_ofModules_of_orderEmbedding_of_forall_lt
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsSeparated π]
    (M : V.Modules) (hq : (toOModulePresheaf π M).IsQuasicoherent)
    (K K' : V.OrderedAffineCover) (e : K.ι ↪o K'.ι) (hU : ∀ i, K'.U (e i) = K.U i)
    (j₀ : K'.ι) (hj₀ : ∀ j : K'.ι, j = j₀ ∨ j ∈ Set.range e) (hlt : ∀ i, e i < j₀) :
    Nonempty ((toOModulePresheaf π M).H0 K' ≃ₗ[R] (toOModulePresheaf π M).H0 K) ∧
      ∀ i : ℕ, Nonempty ((toOModulePresheaf π M).HSucc K' i ≃ₗ[R]
        (toOModulePresheaf π M).HSucc K i) := by
  have _ := hU
  have _ := hj₀
  have _ := hlt
  exact nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated π M hq K' K

end AlgebraicGeometry.OModulePresheaf
