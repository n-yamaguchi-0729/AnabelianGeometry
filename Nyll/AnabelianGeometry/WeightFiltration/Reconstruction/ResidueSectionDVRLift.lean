/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueSectionComplementLift
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral

/-! # Lifts of proper smooth curves with a single auxiliary section -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- A compact lift retaining a prescribed pair of sections and inducing the
original compact isomorphism on the distinguished fibre. -/
@[expose] def OnePointResidueIsomorphismsLift
    {A S C D : Scheme} (s : S ⟶ A) (c : C ⟶ A) (d : D ⟶ A)
    (m : A ⟶ C) (n : A ⟶ D) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _) : Prop :=
  ∀ W : pullback s c ≅ pullback s d,
    W.hom ≫ pullback.fst s d = pullback.fst s c →
    chosenPlaceResidueSection s c m hm ≫ W.hom = chosenPlaceResidueSection s d n hn →
    ∃ (F : C ≅ D) (_hF : F.hom ≫ d = c),
      m ≫ F.hom = n ∧ W.hom ≫ pullback.snd s d = pullback.snd s c ≫ F.hom

/-- The support complement of a section in a separated model has exactly
that section as its complement. -/
theorem complement_section_range {A C : Scheme} (c : C ⟶ A) [IsSeparated c]
    (m : A ⟶ C) (hm : m ≫ c = 𝟙 _) :
    (Set.range m.ker.supportComplement.ι)ᶜ = Set.range m := by
  have : IsClosedImmersion (m ≫ c) := by rw [hm]; infer_instance
  have : IsClosedImmersion m := IsClosedImmersion.of_comp m c
  rw [Scheme.Opens.range_ι]
  change ((m.ker.support : Set C)ᶜ)ᶜ = Set.range m
  rw [compl_compl, Scheme.Hom.support_ker, m.isClosedEmbedding.isClosed_range.closure_eq]

/-- A smooth geometrically connected model over a regular domain is integral. -/
theorem smoothConnectedModel_isIntegral
    {A : Type} [CommRing A] [IsDomain A] [IsRegularRing A]
    {C : Scheme} (c : C ⟶ Spec (.of A)) [Smooth c] [GeometricallyConnected c] :
    IsIntegral C := by
  have : ConnectedSpace C := GeometricallyConnected.connectedSpace c c.isOpenMap
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  apply isIntegral_of_connected_of_isDomain_stalk
  intro x
  have : IsRegularLocalRing (C.presheaf.stalk x) :=
    Smooth.isRegularLocalRing_stalk_over_spec c x
  exact IsRegularLocalRing.isDomain _

/-- A lift theorem for once-punctured models over a DVR gives the compact
lift theorem at the same section, without further hypotheses on the models. -/
theorem onePointResidueIsomorphismsLift_of_punctured
    {A k : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field k]
    {C D : Scheme} (s : Spec (.of k) ⟶ Spec (.of A))
    (c : C ⟶ Spec (.of A)) (d : D ⟶ Spec (.of A)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    (m : Spec (.of A) ⟶ C) (n : Spec (.of A) ⟶ D)
    (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _)
    (hlift : MarkedResidueOpenIsomorphismsLift s c d
      m.ker.supportComplement.ι n.ker.supportComplement.ι) :
    OnePointResidueIsomorphismsLift s c d m n hm hn := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have : IsIntegral C := smoothConnectedModel_isIntegral c
  have : IsIntegral D := smoothConnectedModel_isIntegral d
  have : IsNoetherian C := LocallyOfFiniteType.isNoetherian c
  have : IsNoetherian D := LocallyOfFiniteType.isNoetherian d
  have : IsNormalIntegral C := Smooth.isNormalIntegral_of_isIntegral c
  have : IsNormalIntegral D := Smooth.isNormalIntegral_of_isIntegral d
  have : IsIntegral (pullback s c : Scheme) := smoothConnectedModel_isIntegral (pullback.fst s c)
  exact fun W hW hmark => hlift.exists_compact_iso m n hm hn
    (complement_section_range c m hm) (complement_section_range d n hn) W hW hmark

end AnabelianGeometry.WeightFiltration
