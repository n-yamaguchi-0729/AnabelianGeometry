/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.CochainBaseChangeEquiv
public import Nyll.SchemeTheory.Cohomology.Cech.ModuleSheafH0
import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs

/-!
# Global sections from base change of the degree-zero Čech kernel
-/

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.OModulePresheaf

open Scheme.TwoAffineOpenCover
open Scheme.Modules (toOModulePresheaf globalSectionsCechH0Equiv)

/-- After extension of scalars, the kernel of the new differential computes sections,
even when taking the original kernel does not commute with tensor product. -/
theorem exists_extendedCyclesSectionsEquiv
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsSeparated f]
    (𝒰 : X.OrderedAffineCover) (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (A : Type u) [CommRing A] [Algebra R A] :
    let p := Limits.pullback.fst f (specMap R A)
    let q := Limits.pullback.snd f (specMap R A)
    let M' := (Scheme.Modules.pullback p).obj M
    let : Module A Γ(M', ⊤) := moduleSectionsOfHom q M' ⊤
    let d := (toOModulePresheaf f M).d 𝒰 0
    ∃ e : LinearMap.ker (d.baseChange A) ≃ₗ[A] Γ(M', ⊤),
      ∀ (a : A) (m : Γ(M, ⊤)),
        e (TwoChartCech.kerBaseChangeHom d A
          (a ⊗ₜ[R] globalSectionsCechH0Equiv f M 𝒰 m)) =
            a • (show Γ(M', ⊤) from Scheme.Modules.pullbackLocalSection p m) := by
  intro p q M' _ d
  let F := toOModulePresheaf f M
  let F' := toOModulePresheaf q M'
  let 𝒱 := 𝒰.baseChange f A
  let augment := globalSectionsCechH0Equiv f M 𝒰
  let augment' := globalSectionsCechH0Equiv q M' 𝒱
  obtain ⟨comparison, comm, pure⟩ :=
    exists_cochain_baseChange_equiv_of_locallyTrivial f 𝒰 M htriv A
  let E (i : ℕ) : A ⊗[R] F.cochain 𝒰 i ≃ₗ[A] F'.cochain 𝒱 i := comparison i
  have comm₀ : (E 1).toLinearMap ∘ₗ d.baseChange A = F'.d 𝒱 0 ∘ₗ (E 0).toLinearMap :=
    comm 0
  have kernel : LinearMap.ker (d.baseChange A) =
      Submodule.comap (E 0).toLinearMap (F'.H0 𝒱) := by
    rw [← LinearEquiv.ker_comp (E 1) (d.baseChange A), comm₀, LinearMap.ker_comp]
  let cycles := (LinearEquiv.ofEq _ _ kernel).trans ((E 0).ofSubmodule' (F'.H0 𝒱))
  refine ⟨cycles.trans augment'.symm, fun a s ↦ augment'.injective ?_⟩
  let s' : Γ(M', ⊤) := Scheme.Modules.pullbackLocalSection p s
  let z : F.cochain 𝒰 0 := (augment s).val
  change augment' (augment'.symm (cycles _)) = augment' (a • s')
  erw [augment'.apply_symm_apply, LinearEquiv.map_smul]
  apply Subtype.ext
  change E 0 (TwoChartCech.kerBaseChangeHom d A (a ⊗ₜ[R] augment s)).val =
    a • (augment' s').val
  rw [TwoChartCech.kerBaseChangeHom_apply_coe, LinearMap.baseChange_tmul,
    Submodule.subtype_apply]
  funext i
  change E 0 (a ⊗ₜ[R] z) i =
    a • F'.res (show 𝒱.inter i ≤ ⊤ from le_top) s'
  have hp := pure 0 a z i
  change E 0 (a ⊗ₜ[R] z) i = a • F'.res ((𝒰.baseChange_inter f A i).le)
    (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app (𝒰.inter i) (z i)) at hp
  rw [hp]
  congr 1
  have hn := Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections_naturality
    p M (show 𝒰.inter i ≤ ⊤ from le_top) s
  change ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app (𝒰.inter i)
      (F.res le_top s) =
    F'.res (p.preimage_mono (show 𝒰.inter i ≤ ⊤ from le_top))
      s' at hn
  change F'.res ((𝒰.baseChange_inter f A i).le)
      (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app (𝒰.inter i)
        (F.res le_top s)) = F'.res le_top s'
  rw [hn]
  exact F'.res_res _ _ _

/-- A bijective base change on the Čech kernel identifies the actual sections after base change. -/
theorem exists_sectionsBaseChangeEquiv_of_bijective_ker
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsSeparated f]
    (𝒰 : X.OrderedAffineCover) (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (A : Type u) [CommRing A] [Algebra R A]
    (hbij : Function.Bijective
      (TwoChartCech.kerBaseChangeHom ((toOModulePresheaf f M).d 𝒰 0) A)) :
    let p := Limits.pullback.fst f (specMap R A)
    let q := Limits.pullback.snd f (specMap R A)
    let M' := (Scheme.Modules.pullback p).obj M
    let : Module R Γ(M, ⊤) := moduleSectionsOfHom f M ⊤
    let : Module A Γ(M', ⊤) := moduleSectionsOfHom q M' ⊤
    ∃ e : A ⊗[R] Γ(M, ⊤) ≃ₗ[A] Γ(M', ⊤),
      ∀ (a : A) (m : Γ(M, ⊤)),
        e (a ⊗ₜ[R] m) = a • (show Γ(M', ⊤) from Scheme.Modules.pullbackLocalSection p m) := by
  intro p q M' _ _
  obtain ⟨e, he⟩ := exists_extendedCyclesSectionsEquiv f 𝒰 M htriv A
  let τ := (globalSectionsCechH0Equiv f M 𝒰).baseChange R A _ _
  let κ := LinearEquiv.ofBijective _ hbij
  refine ⟨τ.trans (κ.trans e), fun a m ↦ ?_⟩
  change e (κ (τ (a ⊗ₜ[R] m))) = _
  simp only [τ]
  exact he a m

end AlgebraicGeometry.OModulePresheaf
