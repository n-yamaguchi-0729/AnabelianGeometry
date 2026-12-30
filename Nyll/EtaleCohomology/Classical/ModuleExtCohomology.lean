/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ModuleExtComparison

/-! # Linearity of the module Ext comparison -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian

namespace EtaleCohomology

variable (X : Scheme.{u}) (R : Type u) [CommRing R]

/-- Forgetting the module structure preserves each scalar endomorphism. -/
theorem forgetCoefficients_smul_id
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) (r : R) :
    (Classical.forgetCoefficients.{u + 1, u, u, u}
    (J := X.smallEtaleTopology) (R := R)).map (r • 𝟙 F) = Classical.coefficientAction F r := by
  ext V a
  rfl

/-- An additive Ext comparison respecting scalar endomorphisms is linear. -/
def linearExtEquiv {C : Type*} [Category C] [Abelian C] [Linear R C]
    [HasExt.{u} C] {A B : C} {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (f : Ext.{u} A B n →+ M) (hf : Function.Bijective f)
    (hs : ∀ (r : R) (e : Ext.{u} A B n),
      f (e.comp (Ext.mk₀ (r • 𝟙 B)) (add_zero n)) = r • f e) :
    Ext.{u} A B n ≃ₗ[R] M where
  toAddEquiv := AddEquiv.ofBijective f hf
  map_smul' r e := (congrArg f (Ext.smul_eq_comp_mk₀ e r)).trans (hs r e)

/-- The original Ext comparison is linear for the existing scalar action
on classical étale cohomology. -/
def etaleModuleExtCohomologyEquiv
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) (n : ℕ) :
    Ext.{u} (etaleFreeIntegerModuleSheaf X R) F n ≃ₗ[R]
      etaleCohomology X R F n := by
  letI := Classical.cohomologyModule.{u + 1, u, u, u, u} F n
  let f := etaleModuleExtCohomologyMap X R F n
  refine linearExtEquiv R f (etaleModuleExtCohomologyMap_bijective X R F n) ?_
  intro r e
  refine (etaleModuleExtCohomologyMap_naturality X R (r • 𝟙 F) n e).trans ?_
  exact congrArg (fun a => Sheaf.H.map a n (f e)) (forgetCoefficients_smul_id X R F r)

/-- The linear comparison retains naturality in the original coefficient map. -/
theorem etaleModuleExtCohomologyEquiv_naturality
    {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} (f : F ⟶ G)
    (n : ℕ) (e : Ext.{u} (etaleFreeIntegerModuleSheaf X R) F n) :
    etaleModuleExtCohomologyEquiv X R G n (e.comp (Ext.mk₀ f) (add_zero n)) =
      Classical.cohomologyMap f n (etaleModuleExtCohomologyEquiv X R F n e) :=
  etaleModuleExtCohomologyMap_naturality X R f n e

end EtaleCohomology
