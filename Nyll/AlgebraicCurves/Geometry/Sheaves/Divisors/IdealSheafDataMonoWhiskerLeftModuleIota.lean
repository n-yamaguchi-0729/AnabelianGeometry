/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.Tensor.FiniteFreeSections
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.SchemeTheory.Modules.LocalMorphisms
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.PullbackCover

/-! # Tensoring a monomorphism with a finite locally free sheaf -/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry.Scheme

namespace Modules

attribute [local instance] Abelian.hasFiniteBiproducts

variable {X : Scheme.{u}} {M N F : X.Modules} (f : M ⟶ N) [Mono f]

private theorem monoOnSum (J : Type u) [Finite J] :
    Mono ((⨁ fun _ : J => 𝟙_ X.Modules) ◁ f) := by
  let A := fun _ : J => 𝟙_ X.Modules
  have : Mono ((𝟙_ X.Modules) ◁ f) := mono_of_mono_fac (leftUnitor_naturality f)
  have : (tensorRight M).IsLeftAdjoint := inferInstance
  have : PreservesBiproduct A (tensorRight M) :=
    preservesBiproduct_of_preservesCoproduct (tensorRight M)
  let e := (tensorRight M).mapBiproduct A
  refine ⟨fun a b h => (cancel_mono e.hom).mp ?_⟩
  apply biproduct.hom_ext
  intro j
  have proj : e.hom ≫ biproduct.π ((tensorRight M).obj ∘ A) j = biproduct.π A j ▷ M :=
    biproduct.lift_π (fun k => (tensorRight M).map (biproduct.π A k)) j
  rw [Category.assoc, Category.assoc, proj]
  apply (cancel_mono ((𝟙_ X.Modules) ◁ f)).mp
  have eq := congrArg (fun g => g ≫ biproduct.π A j ▷ N) h
  simp only [Category.assoc, whisker_exchange] at eq
  simpa only [Category.assoc] using eq

private theorem monoOnFree (J : Type u) [Finite J]
    (basis : F ≅ (SheafOfModules.free J : X.Modules)) : Mono (F ◁ f) := by
  let e : F ≅ ⨁ (fun _ : J => 𝟙_ X.Modules) :=
    basis ≪≫ (ρ_ _).symm ≪≫ finiteFreeTensorIsoBiproduct J (𝟙_ X.Modules)
  have := monoOnSum f J
  have : Mono (e.hom ▷ M) := IsIso.mono_of_iso _
  exact mono_of_mono_fac (whisker_exchange e.hom f)

private theorem monoOnOpen (U : X.Opens) : Mono ((Modules.pullback U.ι).map f) := by
  have : Mono ((restrictFunctor U.ι).map f) :=
    (Hom.mono_iff_injective _).mpr fun W =>
      (Hom.mono_iff_injective f).mp inferInstance (U.ι ''ᵁ W)
  exact mono_of_mono_fac ((restrictFunctorIsoPullback U.ι).inv.naturality f)

theorem IsLocallyFreeOfRank.mono_whiskerLeft {n : ℕ} (hF : IsLocallyFreeOfRank n F) :
    Mono (F ◁ f) := by
  choose U mem basis using hF.exists_trivialization
  refine ⟨fun a b eq => Stacks.AlgebraicGeometry.ModuleHomGlue.hom_ext_of_pullbackCover
    U (fun x => ⟨x, mem x⟩) ?_⟩
  intro x
  let P := Modules.pullback (U x).ι
  have : Mono (P.map f) := monoOnOpen f (U x)
  obtain ⟨e⟩ := basis x
  have : Mono (P.obj F ◁ P.map f) := monoOnFree (P.map f) (ULift.{u} (Fin n)) e
  have : Mono (P.map (F ◁ f)) := by
    rw [Functor.Monoidal.map_whiskerLeft]
    infer_instance
  apply (cancel_mono (P.map (F ◁ f))).mp
  rw [← P.map_comp, ← P.map_comp, eq]

end Modules

theorem IdealSheafData.mono_whiskerLeft_moduleIota {X : Scheme.{u}} (I : X.IdealSheafData)
    {n : ℕ} (F : X.Modules) (hF : Modules.IsLocallyFreeOfRank n F) : Mono (F ◁ I.moduleι) := by
  have : Mono I.moduleι :=
    ⟨fun _ _ w => (cancel_mono (kernel.ι I.subschemeι.unitToPushforwardUnit)).mp w⟩
  exact Modules.IsLocallyFreeOfRank.mono_whiskerLeft I.moduleι hF

end AlgebraicGeometry.Scheme
