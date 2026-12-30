/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueSectionDVRLift
public import Nyll.SchemeTheory.RingTheory.GenericFiber.GenericSmoothParameterLift

/-! # Henselian lifting on the one-point parameter chart -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace AnabelianGeometry.WeightFiltration

private theorem singleton_iUnion {X : Type} (f : Unit → Set X) : (⋃ t, f t) = f () :=
  Set.Subset.antisymm (Set.iUnion_subset fun t => by cases t; exact Set.Subset.rfl)
    (Set.subset_iUnion f ())

/-- For a single section on either side, lifting parameter points at this
DVR suffices for lifting the actual compact residue isomorphism. -/
theorem NativeMarkedParameterFamily.compact_lifts_of_parameterLifts
    {E T S : Type} [Field E] [CommRing T] [CommRing S] [Algebra S E]
    (ψ : T →+* S) {C D : Scheme}
    (c : C ⟶ Spec (.of T)) (d : D ⟶ Spec (.of T)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    (m : Unit → (Spec (.of T) ⟶ C)) (n : Unit → (Spec (.of T) ⟶ D))
    (hm : ∀ i, m i ≫ c = 𝟙 _) (hn : ∀ i, n i ≫ d = 𝟙 _)
    (F : NativeMarkedParameterFamily E T S Unit Unit ψ c d m n hm hn)
    {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (η : S →+* A)
    (hLift :
      let τ := Equiv.refl Unit
      let _ := F.ring τ
      let _ := F.algebra τ
      ∀ u : F.parameter τ →+* ResidueField A,
        u.comp (algebraMap S (F.parameter τ)) = (residue A).comp η →
        ∃ z : F.parameter τ →+* A, z.comp (algebraMap S (F.parameter τ)) = η ∧
          (residue A).comp z = u) :
    let bS := Spec.map (CommRingCat.ofHom ψ)
    let bA := Spec.map (CommRingCat.ofHom η)
    let s := Spec.map (CommRingCat.ofHom (residue A))
    let cS := pullback.snd c bS
    let dS := pullback.snd d bS
    let cA := pullback.snd cS bA
    let dA := pullback.snd dS bA
    let mS := baseChangeBoundarySection c bS (m ()) (hm ())
    let nS := baseChangeBoundarySection d bS (n ()) (hn ())
    let hmS : mS ≫ cS = 𝟙 _ := baseChangeBoundarySection_snd c bS (m ()) (hm ())
    let hnS : nS ≫ dS = 𝟙 _ := baseChangeBoundarySection_snd d bS (n ()) (hn ())
    let mA := baseChangeBoundarySection cS bA mS hmS
    let nA := baseChangeBoundarySection dS bA nS hnS
    let hmA : mA ≫ cA = 𝟙 _ := baseChangeBoundarySection_snd cS bA mS hmS
    let hnA : nA ≫ dA = 𝟙 _ := baseChangeBoundarySection_snd dS bA nS hnS
    OnePointResidueIsomorphismsLift s cA dA mA nA hmA hnA := by
  intro bS bA s cS dS cA dA mS nS hmS hnS mA nA hmA hnA
  let τ₀ := Equiv.refl Unit
  have : SmoothOfRelativeDimension 1 cS :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback c bS) inferInstance
  have : SmoothOfRelativeDimension 1 dS :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback d bS) inferInstance
  have : SmoothOfRelativeDimension 1 cA :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback cS bA) inferInstance
  have : SmoothOfRelativeDimension 1 dA :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback dS bA) inferInstance
  apply onePointResidueIsomorphismsLift_of_punctured s cA dA mA nA hmA hnA
  refine F.openIsomorphismsLift ψ c d m n hm hn η (RingEquiv.refl (ResidueField A))
    mA.ker.supportComplement.ι nA.ker.supportComplement.ι ?_ ?_ ?_ ?_ ?_
  · rw [singleton_iUnion]
    exact complement_section_range cA mA hmA
  · rw [singleton_iUnion]
    exact complement_section_range dA nA hnA
  · exact fun _ _ _ _ => Subsingleton.elim _ _
  · exact fun _ _ _ _ => Subsingleton.elim _ _
  · intro τ
    have hτ : τ = τ₀ := Equiv.ext fun _ => Subsingleton.elim _ _
    subst τ
    exact hLift

/-- The one-point parameter family gives a compact lift at every henselian
DVR whose closed point belongs to a fixed nonempty open of the base. -/
theorem NativeMarkedParameterFamily.exists_henselian_compact_lifts
    {E T S : Type} [Field E] [CommRing T] [CommRing S] [IsDomain S] [IsNoetherianRing S]
    [Algebra S E] [IsFractionRing S E]
    (ψ : T →+* S) {C D : Scheme}
    (c : C ⟶ Spec (.of T)) (d : D ⟶ Spec (.of T)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    (m : Unit → (Spec (.of T) ⟶ C)) (n : Unit → (Spec (.of T) ⟶ D))
    (hm : ∀ i, m i ≫ c = 𝟙 _) (hn : ∀ i, n i ≫ d = 𝟙 _)
    (F : NativeMarkedParameterFamily E T S Unit Unit ψ c d m n hm hn) :
    ∃ r : S, r ≠ 0 ∧
    ∀ {A : Type} [CommRing A] [IsDomain A] [HenselianLocalRing A] [IsDiscreteValuationRing A]
      (η : S →+* A), IsUnit (η r) →
    let bS := Spec.map (CommRingCat.ofHom ψ)
    let bA := Spec.map (CommRingCat.ofHom η)
    let s := Spec.map (CommRingCat.ofHom (residue A))
    let cS := pullback.snd c bS
    let dS := pullback.snd d bS
    let cA := pullback.snd cS bA
    let dA := pullback.snd dS bA
    let mS := baseChangeBoundarySection c bS (m ()) (hm ())
    let nS := baseChangeBoundarySection d bS (n ()) (hn ())
    let hmS : mS ≫ cS = 𝟙 _ := baseChangeBoundarySection_snd c bS (m ()) (hm ())
    let hnS : nS ≫ dS = 𝟙 _ := baseChangeBoundarySection_snd d bS (n ()) (hn ())
    let mA := baseChangeBoundarySection cS bA mS hmS
    let nA := baseChangeBoundarySection dS bA nS hnS
    let hmA : mA ≫ cA = 𝟙 _ := baseChangeBoundarySection_snd cS bA mS hmS
    let hnA : nA ≫ dA = 𝟙 _ := baseChangeBoundarySection_snd dS bA nS hnS
    OnePointResidueIsomorphismsLift s cA dA mA nA hmA hnA := by
  let : ∀ τ, CommRing (F.parameter τ) := F.ring
  let : ∀ τ, Algebra S (F.parameter τ) := F.algebra
  let τ₀ := Equiv.refl Unit
  have := F.finiteType τ₀
  have := F.genericEtale τ₀
  obtain ⟨r, hr, hLift⟩ :=
    Algebra.exists_away_henselianParameterLifts.{0, 0} S E (F.parameter τ₀)
  refine ⟨r, hr, ?_⟩
  intro A hA hdom hhensel hdvr η hη
  exact F.compact_lifts_of_parameterLifts ψ c d m n hm hn η (hLift η hη)

end AnabelianGeometry.WeightFiltration
