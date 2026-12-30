/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.CommonSplitMarkedModels
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NumberFieldBoundarySections
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueSectionDVRLift
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitMarkedOpenModel
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Finding a common pair of models and one auxiliary source section -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- A single rational point on the proper geometric curve descends to a
finite Galois stage above a prescribed one. -/
theorem exists_auxiliary_section_above
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] [IsAlgClosed Ω]
    (E : FiniteGaloisIntermediateField k Ω) {C : Scheme} (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] :
    ∃ F : FiniteGaloisIntermediateField k Ω, E ≤ F ∧
      ∃ m : Spec (.of F) ⟶ pullback c (Spec.algebraMap k F),
        m ≫ pullback.snd c (Spec.algebraMap k F) = 𝟙 _ := by
  let b := Spec.algebraMap k Ω
  let Z := pullback c b
  let f := pullback.snd c b
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton f
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨z, _, hz⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := Z))
    isOpen_univ.isLocallyClosed
  let t := (pointEquivClosedPoint f).symm ⟨z, hz⟩
  have ht : (t.val ≫ pullback.fst c b) ≫ c = b := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, t.property, Category.id_comp]
  obtain ⟨S, q, hq, _⟩ := exists_finiteGaloisField_lifting_rationalPoints k Ω c
    (fun _ : Unit => t.val ≫ pullback.fst c b) (fun _ => ht)
  let F := E ⊔ S
  let i := IntermediateField.inclusion ((FiniteGaloisIntermediateField.le_iff S F).mp le_sup_right)
  let r := Spec.map (CommRingCat.ofHom i.toRingHom)
  have hr : r ≫ Spec.algebraMap k S = Spec.algebraMap k F := by
    unfold r
    rw [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g : k →+* F => Spec.map (CommRingCat.ofHom g)) (RingHom.ext i.commutes)
  have h : (r ≫ q ()) ≫ c = (𝟙 _) ≫ Spec.algebraMap k F := by
    rw [Category.assoc, hq, hr, Category.id_comp]
  exact ⟨F, le_sup_left, pullback.lift (r ≫ q ()) (𝟙 _) h, pullback.lift_snd ..⟩

/-- Proper smooth curves admit common coefficient models above a prescribed
finite Galois stage with one auxiliary section on the source. The section
is unrelated to the boundary of the original curve. -/
theorem exists_auxiliary_section_models
    (k Ω : Type) [Field k] [CharZero k] [Field.FG k] [Field Ω] [Algebra k Ω]
    [IsSepClosure k Ω] [IsAlgClosed Ω] (E : FiniteGaloisIntermediateField k Ω)
    {C D : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d] [GeometricallyIntegral c] :
    ∃ (F : FiniteGaloisIntermediateField k Ω) (T : Subalgebra ℤ F),
      E ≤ F ∧ T.FG ∧ IsFractionRing T F ∧
      let a := Spec.algebraMap k F
      let b := Spec.algebraMap T F
      ∃ (X Y : Scheme) (f : X ⟶ Spec (.of T)) (g : Y ⟶ Spec (.of T))
        (u : pullback c a ⟶ X) (v : pullback d a ⟶ Y) (s : Spec (.of T) ⟶ X),
        IsProper f ∧ IsProper g ∧ SmoothOfRelativeDimension 1 f ∧
        SmoothOfRelativeDimension 1 g ∧ GeometricallyConnected f ∧ GeometricallyConnected g ∧
        IsPullback u (pullback.snd c a) f b ∧ IsPullback v (pullback.snd d a) g b ∧
        s ≫ f = 𝟙 _ := by
  obtain ⟨F, hEF, m, hm⟩ := exists_auxiliary_section_above k Ω E c
  let a := Spec.algebraMap k F
  let cF := pullback.snd c a
  let dF := pullback.snd d a
  let n : Empty → (Spec (.of F) ⟶ pullback d a) := Empty.elim
  have hn (i : Empty) : n i ≫ dF = 𝟙 _ := i.elim
  obtain ⟨T, hT, hfrac, _, hX, hY⟩ := exists_common_coefficient_ring_of_split_sections
    k Ω c d F (fun _ : Unit => m) n (fun _ => hm) hn
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _) 1 one_ne_zero
  have hM : (Set.range m.ker.supportComplement.ι)ᶜ =
      ⋃ i : Unit, Set.range ((fun _ : Unit => m) i) := by
    rw [Set.iUnion_const]
    exact complement_section_range cF m hm
  have hN : (Set.range (𝟙 (pullback d a)))ᶜ = ⋃ i, Set.range (n i) := by
    ext z
    refine ⟨fun h => (h ⟨z, rfl⟩).elim, ?_⟩
    intro h
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp h
    exact i.elim
  obtain ⟨X, f, u, s, _, _, hpf, hsf, hcf, hu, hs, _⟩ :=
    exists_splitMarkedOpenModel_of_splitMarkedProperCurveModel cF m.ker.supportComplement.ι
      (fun _ : Unit => m) (fun _ => hm) hM hX
  obtain ⟨Y, g, v, _, _, _, hpg, hsg, hcg, hv, _⟩ :=
    exists_splitMarkedOpenModel_of_splitMarkedProperCurveModel dF (𝟙 _) n hn hN hY
  exact ⟨F, T, hEF, hT, hfrac, X, Y, f, g, u, v, s (), hpf, hpg, hsf, hsg, hcf, hcg,
    hu, hv, hs ()⟩

end AnabelianGeometry.WeightFiltration
