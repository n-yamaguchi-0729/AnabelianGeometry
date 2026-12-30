/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.CommonMarkedParameterModels
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueSectionDVRLift
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitMarkedOpenModel

/-! # The native parameter test on the given once-punctured models -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

private theorem onePointModelData
    {K R : Type} [Field K] [CommRing R] [Algebra R K] {C : Scheme}
    (c : C ⟶ Spec (.of R)) [IsProper c] (m : Spec (.of R) ⟶ C) (hm : m ≫ c = 𝟙 _) :
    let a := Spec.algebraMap R K
    let cK := pullback.snd c a
    let mK := baseChangeBoundarySection c a m hm
    let j := mK.ker.supportComplement.ι
    ∃ (I : C.IdealSheafData)
      (v : (mK.ker.supportComplement : Scheme) ⟶ (I.supportComplement : Scheme)),
      IsFiniteEtale (I.subschemeι ≫ c) ∧
      (I.support : Set C) = ⋃ i : Unit, Set.range ((fun _ : Unit => m) i) ∧
      v ≫ I.supportComplement.ι = j ≫ pullback.fst c a ∧
      IsPullback (j ≫ cK) v a (I.supportComplement.ι ≫ c) := by
  intro a cK mK j
  have hmK : mK ≫ cK = 𝟙 _ := baseChangeBoundarySection_snd c a m hm
  refine exists_splitMarkedOpenModel cK c j (pullback.fst c a)
    (IsPullback.of_hasPullback c a) (fun _ : Unit => mK) (fun _ => hmK) ?_
    (fun _ => m) (fun _ => hm) (fun _ _ _ _ => Subsingleton.elim _ _)
    (fun _ => baseChangeBoundarySection_fst c a m hm)
  rw [Set.iUnion_const]
  exact complement_section_range cK mK hmK

private theorem nonempty_model_section_complement
    (K : Type) [Field K] {R : Type} [CommRing R] [Algebra R K] {C : Scheme}
    (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (m : Spec (.of R) ⟶ C) (hm : m ≫ c = 𝟙 _) : Nonempty m.ker.supportComplement := by
  let i := m.ker.supportComplement.ι
  let a := Spec.algebraMap R K
  have h := residueSection_complement_nonempty a c i m hm (complement_section_range c m hm)
  exact Nonempty.map (pullback.snd a (i ≫ c)) h

/-- Construct a native parameter family directly on a given pair of
once-punctured models, retaining the sections and the compactifications. -/
theorem exists_onePointParameterFamily
    {K : Type} [Field K] [CharZero K] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    [Algebra K Ω] (R : Subalgebra ℤ K) (hR : R.FG) [IsFractionRing R K]
    {C D : Scheme} (c : C ⟶ Spec (.of R)) (d : D ⟶ Spec (.of R))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (m : Spec (.of R) ⟶ C) (n : Spec (.of R) ⟶ D) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _)
    (hC : 2 ≤ geometricGenus K (pullback.snd c (Spec.algebraMap R K)))
    (hD : 2 ≤ geometricGenus K (pullback.snd d (Spec.algebraMap R K)))
    (haff : IsAffineOpen m.ker.supportComplement) (hbff : IsAffineOpen n.ker.supportComplement) :
    ∃ (S : Subalgebra ℤ K) (hle : R ≤ S), S.FG ∧
      Nonempty (NativeMarkedParameterFamily K R S Unit Unit (Subalgebra.inclusion hle).toRingHom
        c d (fun _ => m) (fun _ => n) (fun _ => hm) (fun _ => hn)) := by
  let a := Spec.algebraMap R K
  let cK := pullback.snd c a
  let dK := pullback.snd d a
  let mK := baseChangeBoundarySection c a m hm
  let nK := baseChangeBoundarySection d a n hn
  have : SmoothOfRelativeDimension 1 cK :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback c a) inferInstance
  have : SmoothOfRelativeDimension 1 dK :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback d a) inferInstance
  have : IsIntegral (pullback c a : Scheme) := GeometricallyIntegral.isIntegral_of_subsingleton cK
  have : IsIntegral (pullback d a : Scheme) := GeometricallyIntegral.isIntegral_of_subsingleton dK
  obtain ⟨I, v, hI, hs, hv, hvp⟩ := onePointModelData (K := K) c m hm
  obtain ⟨J, w, hJ, ht, hw, hwp⟩ := onePointModelData (K := K) d n hn
  let M : MarkedOpenModel R cK mK.ker.supportComplement.ι (fun _ : Unit => mK) :=
    ⟨C, c, pullback.fst c a, fun _ => m, I, v, inferInstance, inferInstance, inferInstance,
      IsPullback.of_hasPullback c a, fun _ => hm, fun _ _ _ _ => Subsingleton.elim _ _,
      fun _ => baseChangeBoundarySection_fst c a m hm, hI, hs, hv, hvp⟩
  let N : MarkedOpenModel R dK nK.ker.supportComplement.ι (fun _ : Unit => nK) :=
    ⟨D, d, pullback.fst d a, fun _ => n, J, w, inferInstance, inferInstance, inferInstance,
      IsPullback.of_hasPullback d a, fun _ => hn, fun _ _ _ _ => Subsingleton.elim _ _,
      fun _ => baseChangeBoundarySection_fst d a n hn, hJ, ht, hw, hwp⟩
  exact exists_common_marked_parameter_models_of_hyperbolic
    K Ω R hR M N inferInstance
    (show 2 < 2 * geometricGenus K cK + Nat.card Unit by
      change 2 ≤ geometricGenus K cK at hC
      omega)
    (show 2 < 2 * geometricGenus K dK + Nat.card Unit by
      change 2 ≤ geometricGenus K dK at hD
      omega)
    (fun _ => ⟨haff, nonempty_model_section_complement K c m hm⟩)
    (fun _ => ⟨hbff, nonempty_model_section_complement K d n hn⟩)

end AnabelianGeometry.WeightFiltration
