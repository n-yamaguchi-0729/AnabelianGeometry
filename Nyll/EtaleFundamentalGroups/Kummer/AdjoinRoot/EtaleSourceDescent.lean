/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Smooth.DifferentialCriteria
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # Étaleness descends along a faithfully flat étale cover of the source -/

public section

noncomputable section

open scoped TensorProduct KaehlerDifferential

namespace EtaleFundamentalGroups.Kummer

universe u

/-- A finitely presented algebra is étale when it has a faithfully flat
étale algebra that is étale over the original base. -/
theorem etale_of_faithfullyFlat_etale_extension
    (B S T : Type u) [CommRing B] [CommRing S] [CommRing T]
    [Algebra B S] [Algebra S T] [Algebra B T] [IsScalarTower B S T]
    [Algebra.FinitePresentation B S] [Algebra.Etale S T] [Module.FaithfullyFlat S T]
    [Algebra.Etale B T] :
    Algebra.Etale B S := by
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale B S T
  let f : Ω[S⁄B] →ₗ[S] T ⊗[S] Ω[S⁄B] := TensorProduct.mk S T Ω[S⁄B] 1
  have hInjective : Function.Injective f :=
    Module.FaithfullyFlat.tensorProduct_mk_injective (A := S) (B := T) Ω[S⁄B]
  let : Subsingleton Ω[S⁄B] := ⟨fun x y ↦
    hInjective (e.injective (Subsingleton.elim (e (f x)) (e (f y))))⟩
  refine Algebra.Etale.iff_formallyUnramified_and_smooth.mpr ⟨⟨inferInstance⟩, ?_⟩
  let : Algebra.Smooth S T := (Algebra.Etale.iff_formallyUnramified_and_smooth.mp ‹_›).2
  let : Algebra.Smooth B T := (Algebra.Etale.iff_formallyUnramified_and_smooth.mp ‹_›).2
  refine ⟨(Algebra.smoothLocus_eq_univ_iff (R := B) (A := S)).mp ?_, inferInstance⟩
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨P, hP⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := S) (B := T) p
  exact Algebra.IsSmoothAt.of_isSmoothAt_of_smooth B S T P.asIdeal inferInstance p.asIdeal
    (congrArg PrimeSpectrum.asIdeal hP)

end EtaleFundamentalGroups.Kummer
