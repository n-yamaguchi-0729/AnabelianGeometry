/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.HomologicalAlgebra.ModuleTwoTermComplexKerMapBaseChangeBijective
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.FlatCochainModules
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteModules
public import Nyll.SchemeTheory.Cohomology.Sheaves.CoherentBaseChange

/-! # A finite free model for degree-zero Čech base change -/

@[expose] public section

universe u

open CategoryTheory
open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

namespace AlgebraicGeometry.OModulePresheaf

/-- Only termwise flatness and finiteness of Čech cohomology enter the truncation. -/
theorem CechFinite.kernelModel
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
    {F : OModulePresheaf f} {𝒰 : X.OrderedAffineCover}
    (finite : F.CechFinite 𝒰) (flat : ∀ i, Module.Flat R (F.cochain 𝒰 i)) :
    ∃ (G : CoherentBaseChange.TwoTermComplex.{u, u} R)
      (ι0 : G.C0 →ₗ[R] F.cochain 𝒰 0)
      (ι1 : G.C1 →ₗ[R] F.cochain 𝒰 1)
      (comm : F.d 𝒰 0 ∘ₗ ι0 = ι1 ∘ₗ G.d),
      ∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective
          (TwoChartCech.kerMapBaseChange G.d (F.d 𝒰 0) ι0 ι1 comm A) :=
  Module.exists_twoTermComplex_kerMapBaseChange_bijective_of_flat_complex R
    (F.cochain 𝒰) (F.d 𝒰) (F.d_comp_d 𝒰) (Fintype.card 𝒰.ι)
    (fun _ h => F.subsingleton_cochain_of_card_le 𝒰 h.le) finite.1 finite.2

theorem exists_twoTermComplex_kerMapBaseChange_bijective_ofModules
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [IsProper f] [Flat f] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (𝒰 : X.OrderedAffineCover) :
    ∃ (G : CoherentBaseChange.TwoTermComplex.{u, u} R)
      (ι0 : G.C0 →ₗ[R] (toOModulePresheaf f M).cochain 𝒰 0)
      (ι1 : G.C1 →ₗ[R] (toOModulePresheaf f M).cochain 𝒰 1)
      (comm : (toOModulePresheaf f M).d 𝒰 0 ∘ₗ ι0 = ι1 ∘ₗ G.d),
      ∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective
          (TwoChartCech.kerMapBaseChange G.d ((toOModulePresheaf f M).d 𝒰 0) ι0 ι1 comm A) :=
  CechFinite.kernelModel (cechFinite_ofModules_of_locallyTrivial f M htriv 𝒰)
    (flat_cochain_ofModules_of_locallyTrivial f M htriv 𝒰)

end AlgebraicGeometry.OModulePresheaf
