/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.MarkedRelativeJacobian
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRResidueCharZeroSpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
public import Nyll.ProCGroups.Abelian.SigmaCoverImage
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.StrictHenselianBoundarySections

/-! # Abelian specialization on both original residue-characteristic-zero fibres -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Cohomology NeronModelInfra GoodReductionJacobian
open ProCGroups ProCGroups.Abelian

open AnabelianGeometry.GeometricFundamentalGroup EtaleFundamentalGroups.Kummer

namespace AnabelianGeometry.WeightFiltration

variable {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
  (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [HenselianRing R (IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Algebra R L] [IsScalarTower R E L]
  [CharZero (IsLocalRing.ResidueField R)]
  {C : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
  (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)] [Nonempty I.subscheme]
  (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ)

local notation "η" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
local notation "U" => (O : Scheme)
variable [ConnectedSpace (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
  [ConnectedSpace (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
  {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c))
  (y : Spec (.of Λ) ⟶
    Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) (O.ι ≫ c))

local notation "g" => Limits.pullback.snd η (O.ι ≫ c)
local notation "h" => Limits.pullback.snd s (O.ι ≫ c)

include I hO in
/-- The residue-characteristic-zero abelian comparison on both original fibres.
The nonempty finite étale boundary supplies the marking sections
and relative Picard scheme. -/
theorem abelianProSigmaMap_markedCompleteDVR_fibres_bijective_residueCharZero
    (sigma : Set ℕ) :
    Function.Bijective
      (AbelianProSigmaQuotient.map sigma (fundamentalGroupHom h y)) ∧
    Function.Bijective
      (AbelianProSigmaQuotient.map sigma (fundamentalGroupHom g x)) := by
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : GeometricallyIntegral c := Smooth.geometricallyIntegral_of_geometricallyConnected c
  obtain ⟨mark, D, hD, _, _, _, hBundle, _⟩ :=
    exists_relativePic0_of_finiteEtale_marked_smoothProper R c I
  let : Smooth D.toBase := hBundle.smooth
  let : IsProper D.toBase := hBundle.proper
  obtain ⟨J, hJ, v, hv, hd, hrange⟩ :=
    exists_finite_sections_of_finiteEtale_strictHenselian (I.subschemeι ≫ c)
  let m (i : J) : SchemeHomOver (𝟙 (Spec (.of R))) c :=
    ⟨v i ≫ I.subschemeι, by rw [Category.assoc, (hv i).2]⟩
  have hi₀ : Nonempty J := by
    let z := Classical.choice (inferInstance : Nonempty I.subscheme)
    have hz : z ∈ ⋃ i, Set.range (v i) := hrange.symm ▸ Set.mem_univ z
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp hz
    exact ⟨i⟩
  let i₀ := Classical.choice hi₀
  have hDistinct : ∀ i j, i ≠ j → Disjoint (Set.range (m i).val) (Set.range (m j).val) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨a, ha⟩ ⟨b, hb⟩
    have hab : v i a = v j b := I.subschemeι.isClosedEmbedding.injective (ha.trans hb.symm)
    exact (Set.disjoint_left.mp (hd i j hij)) (Set.mem_range_self a) ⟨b, hab.symm⟩
  have hRange : (Set.range O.ι)ᶜ = ⋃ i, Set.range (m i).val := by
    rw [Scheme.Opens.range_ι, hO, compl_compl, ← I.range_subschemeι]
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      have ha : a ∈ ⋃ i, Set.range (v i) := hrange.symm ▸ Set.mem_univ a
      obtain ⟨i, b, hb⟩ := Set.mem_iUnion.mp ha
      exact Set.mem_iUnion.mpr ⟨i, b, congrArg I.subschemeι hb⟩
    · intro hz
      obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hz
      exact ⟨v i a, rfl⟩
  obtain ⟨t⟩ := nonempty_fiber_iso (x ≫ g) (y ≫ h)
  obtain ⟨e, sp, he, hsp⟩ := exists_markedCompleteDVR_abelianSpecialization_residueCharZero
    R c I O hO x y hD i₀ m hDistinct hRange t sigma
  have he' : AbelianProSigmaQuotient.map sigma (fundamentalGroupHom h y) =
      ContinuousMonoidHom.toContinuousMonoidHom e := by
    apply AbelianProSigmaQuotient.hom_ext
    intro v
    exact (he v).symm
  refine ⟨he'.symm ▸ e.bijective, ?_⟩
  let w := AbelianProSigmaQuotient.congr sigma (continuousConjAut t)
  let a := AbelianProSigmaQuotient.map sigma (fundamentalGroupHom g x)
  have hEq : (ContinuousMonoidHom.toContinuousMonoidHom w).comp a =
      ContinuousMonoidHom.toContinuousMonoidHom (sp.trans e) := by
    apply AbelianProSigmaQuotient.hom_ext
    intro v
    exact (hsp v).symm
  have hcomp : Function.Bijective ((ContinuousMonoidHom.toContinuousMonoidHom w).comp a) :=
    hEq.symm ▸ (sp.trans e).bijective
  exact (Function.Bijective.of_comp_iff' w.bijective a).mp hcomp


end AnabelianGeometry.WeightFiltration
