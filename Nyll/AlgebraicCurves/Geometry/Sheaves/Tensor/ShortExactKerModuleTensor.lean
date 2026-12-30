/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafDataMonoWhiskerLeftModuleIota
public import Nyll.SchemeTheory.Modules.Tensor.PushforwardUnitTensorIsoPushforwardPullback
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Corner

/-! # Exact restriction to a closed subscheme -/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {Z X : Scheme.{u}}

namespace Modules

theorem IsLocallyFreeOfRank.tensorLeft_exact {n : ℕ} {F : X.Modules}
    (hF : IsLocallyFreeOfRank n F) (S : ShortComplex X.Modules) (hs : S.ShortExact) :
    (S.map (tensorLeft F)).ShortExact := by
  have hc : PreservesFiniteColimits (tensorLeft F) := inferInstance
  have : (tensorLeft F).Additive :=
    preservesFiniteColimits_le_additiveFunctor X.Modules X.Modules (tensorLeft F) hc
  have : PreservesFiniteLimits (tensorLeft F) := by
    apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono (tensorLeft F)).mpr
    intro T ht
    have : Mono T.f := ht.mono_f
    exact ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
      (tensorLeft F)).mp hc T ht).1, IsLocallyFreeOfRank.mono_whiskerLeft T.f hF⟩
  exact hs.map_of_exact (tensorLeft F)

theorem epi_structure_quotient (i : Z ⟶ X) [IsClosedImmersion i] :
    Epi i.unitToPushforwardUnit := by
  apply (Hom.epi_iff_locallySurjective _).mpr
  intro U s x hx
  obtain ⟨V, affine, mem, sub⟩ := (Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X)) hx
  refine ⟨V, sub, mem, ?_⟩
  exact (isClosedImmersion_iff_isAffineHom.mp (inferInstance : IsClosedImmersion i)).2 V affine
    (((Modules.pushforward i).obj (𝟙_ Z.Modules)).presheaf.map (homOfLE sub).op s)

/-- Cancel pushforward and pullback along an isomorphism. -/
noncomputable def pushforwardPullbackObjIsoOfIsIso (i : Z ⟶ X) [IsIso i] (F : X.Modules) :
    (Modules.pushforward i).obj ((Modules.pullback i).obj F) ≅ F := by
  have : (Modules.pullback i).IsEquivalence :=
    Stacks.AlgebraicGeometry.AffineBaseChangeIso.isEquivalence_pullback i
  have : IsIso (pullbackPushforwardAdjunction i).unit :=
    (pullbackPushforwardAdjunction i).unit_isIso_of_L_fully_faithful
  exact (asIso ((pullbackPushforwardAdjunction i).unit.app F)).symm

/-- Pushforward and pullback identification along the given factorization. -/
noncomputable def pushforwardPullbackObjIsoOfFac {Z' : Scheme.{u}} (i : Z ⟶ X) (j : Z' ⟶ X)
    (e : Z ⟶ Z') [IsIso e] (fac : e ≫ j = i) (F : X.Modules) :
    (Modules.pushforward i).obj ((Modules.pullback i).obj F) ≅
      (Modules.pushforward j).obj ((Modules.pullback j).obj F) := by
  subst i
  exact (pushforwardComp e j).symm.app _ ≪≫ (Modules.pushforward j).mapIso
    ((Modules.pushforward e).mapIso ((pullbackComp e j).symm.app F) ≪≫
      pushforwardPullbackObjIsoOfIsIso e _)

end Modules

namespace IdealSheafData

/-- Sequence associated with the structure sheaf. -/
noncomputable def structureSequence (I : X.IdealSheafData) : ShortComplex X.Modules :=
  ShortComplex.mk I.moduleι I.subschemeι.unitToPushforwardUnit
    (kernel.condition I.subschemeι.unitToPushforwardUnit)

theorem structureSequence_exact (I : X.IdealSheafData) : I.structureSequence.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ (Modules.epi_structure_quotient I.subschemeι)
  · exact ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel I.subschemeι.unitToPushforwardUnit)
  · exact ⟨fun _ _ w => (cancel_mono (kernel.ι I.subschemeι.unitToPushforwardUnit)).mp w⟩

end IdealSheafData

namespace Modules

theorem exists_shortExact_ker_module_tensor_of_isClosedImmersion
    (i : Z ⟶ X) [IsClosedImmersion i] {n : ℕ} (F : X.Modules) (hF : IsLocallyFreeOfRank n F) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧
      Nonempty (S.X₁ ≅ i.ker.module ⊗ F) ∧ Nonempty (S.X₂ ≅ F) ∧
      Nonempty (S.X₃ ≅ (Modules.pushforward i).obj ((Modules.pullback i).obj F)) := by
  let e := pushforwardPullbackObjIsoOfFac i i.ker.subschemeι i.toImage i.toImage_imageι F
  exact ⟨_, hF.tensorLeft_exact _ i.ker.structureSequence_exact, ⟨β_ _ _⟩, ⟨ρ_ F⟩,
    ⟨β_ _ _ ≪≫ projectionIsoOfLocallyFree i.ker.subschemeι F hF ≪≫ e.symm⟩⟩

end Modules
end AlgebraicGeometry.Scheme
