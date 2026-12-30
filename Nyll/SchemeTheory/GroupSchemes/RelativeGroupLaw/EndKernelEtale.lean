/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.EndDegree
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair

import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Nyll.SchemeTheory.Etale.GeometricFiberSplitSection
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite

/-! # Étale endomorphism kernels and their rational points -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace GoodReductionJacobian.RelativeGroupLaw

section Field

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

/-- Any arrow over a proper structure morphism to a separated target is proper.
Apply this to the endomorphism itself, then pull back along the unit. -/
theorem isFinite_endKerStr (L : RelativeGroupLaw K f) [IsProper f] (β : SchemeHomOver f f)
    [Etale (L.endKerStr β)] : IsFinite (L.endKerStr β) := by
  have : IsProper (β.val ≫ f) := by rw [β.property]; infer_instance
  have : IsProper β.val := IsProper.of_comp β.val f
  have : IsProper (L.endKerStr β) := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback β.val (L.one (𝟙 _)).val) inferInstance
  have : LocallyQuasiFinite (L.endKerStr β) :=
    (AlgebraicGeometry.locallyQuasiFinite_of_etale (L.endKerStr β)).2
  exact IsFinite.of_isProper_of_locallyQuasiFinite (L.endKerStr β)

/-- Fibre of evaluation at the unit on rational points. -/
abbrev KerPts (L : RelativeGroupLaw K f) (β : SchemeHomOver f f) : Type u :=
  {x : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f //
    NeronModelInfra.schemeHomOverComp x β = L.one (𝟙 _)}

/-- Sections of the cartesian square give exactly the rational points of the kernel. -/
def kerPtsEquiv (L : RelativeGroupLaw K f) (β : SchemeHomOver f f) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (L.endKerStr β) ≃ KerPts L β :=
  L.unitKernelPointEquiv β (𝟙 _)

/-- Counting sections is invariant under changing the presentation of the point set. -/
theorem finite_points_card_of_equiv [IsAlgClosed K] [IsFinite f] [Etale f] {P : Type u}
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f ≃ P) :
    Finite P ∧ Nat.card P = f.finrank (IsLocalRing.closedPoint K) := by
  obtain ⟨h, eq⟩ := finite_and_natCard_schemeHomOver_eq_finrank f
  exact ⟨e.finite_iff.mp h, (Nat.card_congr e.symm).trans eq⟩

end Field

/-- The finite étale kernel count expressed using the kernel degree. -/
theorem isFinite_endKerStr_and_natCard_eq_endDegree_of_etale
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    [IsProper f]
    (L : RelativeGroupLaw K f) (β : SchemeHomOver f f) [Etale (L.endKerStr β)] :
    IsFinite (L.endKerStr β) ∧
      Finite {x : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f //
        NeronModelInfra.schemeHomOverComp x β = L.one (𝟙 (Spec (CommRingCat.of K)))} ∧
      Nat.card {x : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f //
        NeronModelInfra.schemeHomOverComp x β = L.one (𝟙 (Spec (CommRingCat.of K)))} = L.endDegree
          β := by
  have hf := L.isFinite_endKerStr β
  obtain ⟨hp, eq⟩ := finite_points_card_of_equiv (L.kerPtsEquiv β)
  exact ⟨hf, hp, eq.trans (L.endDegree_of_isFinite β).symm⟩

end GoodReductionJacobian.RelativeGroupLaw
