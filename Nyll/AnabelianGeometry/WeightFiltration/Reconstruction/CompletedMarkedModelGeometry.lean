/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedMarkedSpecializationGeometry

/-! # Geometry of the marked models at completion -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open EtaleFundamentalGroups NeronModelInfra

namespace AnabelianGeometry.WeightFiltration

section

variable {A E L k : Type} [CommRing A] [IsLocalRing A] [Field E] [Field L] [Field k]
  [IsAlgClosed L] (R : ValuationSubring E) [IsDiscreteValuationRing R]
  [Algebra E L] [Algebra R L] [Algebra k (ResidueField R)] [IsAlgClosed (ResidueField R)]
  (i : A →+* R) (e : ResidueField A ≃+* k)
  {C : Scheme} (c : C ⟶ Spec (.of A)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyConnected c] (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
  {T : Type} (m : T → (Spec (.of A) ⟶ C)) (hm : ∀ a, m a ≫ c = 𝟙 _)

local notation "d₀" => Spec.map (CommRingCat.ofHom i)
local notation "s" => Spec.map (CommRingCat.ofHom (e.toRingHom.comp (residue A)))
local notation "r" => Spec.map (CommRingCat.ofHom (residue R))
local notation "β" => Spec.algebraMap k (ResidueField R)
local notation "Cᵣ" => (pullback c d₀ : Scheme)
local notation "cᵣ" => pullback.snd c d₀
local notation "B" => I.comap (pullback.fst c d₀)
local notation "Q" => Scheme.IdealSheafData.supportComplement B
local notation "O" => ((Scheme.Opens.ι Q) ≫ cᵣ)
local notation "Cₛ" => (pullback s c : Scheme)
local notation "cₛ" => pullback.fst s c
local notation "Uₛ" => (pullback s (I.supportComplement.ι ≫ c) : Scheme)
local notation "iₛ" => coefficientModelMap s c I.supportComplement.ι
local notation "Z" => (pullback cₛ β : Scheme)
local notation "V" => (pullback r O : Scheme)
local notation "bRE" => Spec.algebraMap R E
local notation "bEL" => Spec.algebraMap E L
local notation "bRL" => Spec.algebraMap R L
local notation "Uη" => (pullback O bRE : Scheme)
local notation "iη" => (Iso.hom (pullbackSymmetry O bRE) ≫
  coefficientModelMap bRE cᵣ (Scheme.Opens.ι Q) ≫ Iso.hom (pullbackSymmetry bRE cᵣ))
local notation "Wη" => (pullback bEL (iη ≫ pullback.snd cᵣ bRE) : Scheme)

/-- Geometry of the completed proper model and its marked complement. -/
structure CompletedMarkedRelativeGeometry : Prop where
  /-- Integrality of the completed marked proper model. -/
  integralR : IsIntegral Cᵣ
  /-- Properness over the completed valuation ring. -/
  properR : IsProper cᵣ
  /-- Smoothness of relative dimension one. -/
  smoothR : SmoothOfRelativeDimension 1 cᵣ
  /-- Geometric integrality over the completed valuation ring. -/
  geomIntegralR : GeometricallyIntegral cᵣ
  /-- Normality of the completed marked proper model. -/
  normalR : @IsNormalIntegral Cᵣ integralR
  /-- The completed proper model is locally Noetherian. -/
  noetherianR : IsLocallyNoetherian Cᵣ
  /-- The completed marked complement is nonempty. -/
  nonemptyOpenR : Nonempty Q
  /-- The boundary is finite étale over the completed valuation ring. -/
  etaleBoundaryR : IsFiniteEtale ((Scheme.IdealSheafData.subschemeι B) ≫ cᵣ)
  /-- Geometric connectedness of the completed proper model. -/
  geomConnectedR : GeometricallyConnected cᵣ
  /-- The original sections are disjoint over the completed valuation ring. -/
  disjointR : ∀ a b, a ≠ b → Disjoint
    (Set.range (baseChangeBoundarySection c d₀ (m a) (hm a)))
    (Set.range (baseChangeBoundarySection c d₀ (m b) (hm b)))
  /-- The completed open complement removes precisely the marked sections. -/
  complementR : (Set.range (Scheme.Opens.ι Q))ᶜ =
    ⋃ a, Set.range (baseChangeBoundarySection c d₀ (m a) (hm a))
  /-- The support ideal is the union of the completed marked sections. -/
  supportR : (Scheme.IdealSheafData.support B : Set Cᵣ) =
    ⋃ a, Set.range (baseChangeBoundarySection c d₀ (m a) (hm a))

/-- Geometry of the original and completed geometric closed fibres. -/
structure CompletedMarkedClosedGeometry (jClosed : V ⟶ Z) : Prop where
  /-- Properness of the original closed fibre. -/
  properClosed : IsProper cₛ
  /-- The original closed fibre is a smooth curve. -/
  smoothClosed : SmoothOfRelativeDimension 1 cₛ
  /-- The original closed fibre is geometrically integral. -/
  geomIntegralClosed : GeometricallyIntegral cₛ
  /-- The original proper closed fibre is integral. -/
  integralClosed : IsIntegral Cₛ
  /-- The original closed-fibre inclusion is an open immersion. -/
  openClosed : IsOpenImmersion iₛ
  /-- The original open closed fibre is integral. -/
  integralOpenClosed : IsIntegral Uₛ
  /-- The original open closed fibre is quasicompact. -/
  compactOpenClosed : CompactSpace Uₛ
  /-- The original open closed fibre is quasiseparated. -/
  separatedOpenClosed : QuasiSeparatedSpace Uₛ
  /-- The completed geometric closed compactification is integral. -/
  integralGeometricClosed : IsIntegral Z
  /-- The completed geometric closed open is integral. -/
  integralGeometricOpenClosed : IsIntegral V
  /-- The completed geometric closed compactification is proper. -/
  properGeometricClosed : IsProper (pullback.snd cₛ β)
  /-- The completed geometric closed compactification is a smooth curve. -/
  smoothGeometricClosed : SmoothOfRelativeDimension 1 (pullback.snd cₛ β)
  /-- The completed geometric closed compactification is normal. -/
  normalGeometricClosed : @IsNormalIntegral Z integralGeometricClosed
  /-- The completed geometric closed open is normal. -/
  normalGeometricOpenClosed : @IsNormalIntegral V integralGeometricOpenClosed
  /-- The completed geometric closed open is locally Noetherian. -/
  noetherianGeometricOpenClosed : IsLocallyNoetherian V
  /-- Inclusion of the completed geometric closed open. -/
  openGeometricClosed : IsOpenImmersion jClosed
  /-- The geometric closed inclusion is quasicompact. -/
  compactGeometricClosedInclusion : QuasiCompact jClosed
  /-- The geometric closed inclusion is quasiseparated. -/
  separatedGeometricClosedInclusion : QuasiSeparated jClosed

/-- Geometry of the original and completed geometric generic fibres. -/
structure CompletedMarkedGenericGeometry : Prop where
  /-- The completed geometric generic compactification is integral. -/
  integralGeometricGeneric : IsIntegral (pullback cᵣ bRL : Scheme)
  /-- The completed geometric generic compactification is normal. -/
  normalGeometricGeneric :
    @IsNormalIntegral (pullback cᵣ bRL : Scheme) integralGeometricGeneric
  /-- The completed generic open immersion. -/
  openGeneric : IsOpenImmersion iη
  /-- The completed generic open is integral. -/
  integralOpenGeneric : IsIntegral Uη
  /-- The completed generic open is quasicompact. -/
  compactOpenGeneric : CompactSpace Uη
  /-- The completed generic open is quasiseparated. -/
  separatedOpenGeneric : QuasiSeparatedSpace Uη
  /-- The completed geometric generic open is integral. -/
  integralGeometricOpenGeneric : IsIntegral Wη
  /-- The completed geometric generic open is quasicompact. -/
  compactGeometricOpenGeneric : CompactSpace Wη

include m hm in
/-- The structure is supplied by the identical relative and closed models,
together with the relative Picard scheme at each marked section. -/
theorem completedMarkedModelGeometry_with_Picard
    (hI : (I.support : Set C) = ⋃ a, Set.range (m a))
    (hInj : ∀ z : Spec (.of A), Function.Injective (fun a => m a z))
    (Jₛ : V ≅ pullback β (iₛ ≫ cₛ)) :
    CompletedMarkedRelativeGeometry R i c I m hm ∧
    CompletedMarkedClosedGeometry R i e c I
      (Jₛ.hom ≫ coefficientModelMap β cₛ iₛ ≫ (pullbackSymmetry β cₛ).hom) ∧
    CompletedMarkedGenericGeometry (L := L) R i c I ∧
    ∀ j₀ : T,
      type_of% (exists_completedMarkedModel_relativePicard_at_section R i c (m j₀) (hm j₀)) := by
  obtain ⟨hRel, hRes, hPic, hGen⟩ :=
    completedMarkedSpecialization_geometry (L := L) R i e c I m hm hI hInj Jₛ
  obtain ⟨hIntR, hPropR, hDimR, hGeomIntR, hNormR, hNoethR,
    hNonempty, hEtR, hDisjR, hRangeR⟩ := hRel
  obtain ⟨hPropₛ, hDimₛ, hGeomIntₛ, hIntₛ, hOpenₛ, hIntOpenₛ,
    hCompactₛ, hQSepₛ, hIntZ, hIntV, hPropZ, hDimZ, hNormZ,
    hNormV, hNoethV, hImmₛ, hQuasiCompactₛ, hQuasiSeparatedₛ⟩ := hRes
  obtain ⟨_, _, hConnR, _, hSupports, _, hGenGeometry⟩ := hGen
  obtain ⟨hIntG, _, _, _, _, hImmE, hIntOpenE, hCompactE,
    hQSepE, hIntW, hCompactW, hNormG⟩ := hGenGeometry
  refine ⟨?_, ?_, ?_, hPic⟩
  · exact ⟨hIntR, hPropR, hDimR, hGeomIntR, hNormR, hNoethR, hNonempty, hEtR, hConnR,
      hDisjR, hRangeR, hSupports⟩
  · exact ⟨hPropₛ, hDimₛ, hGeomIntₛ, hIntₛ, hOpenₛ, hIntOpenₛ, hCompactₛ, hQSepₛ,
      hIntZ, hIntV, hPropZ, hDimZ, hNormZ, hNormV, hNoethV,
      hImmₛ, hQuasiCompactₛ, hQuasiSeparatedₛ⟩
  · exact ⟨hIntG, hNormG, hImmE, hIntOpenE, hCompactE, hQSepE, hIntW, hCompactW⟩

end

end AnabelianGeometry.WeightFiltration
