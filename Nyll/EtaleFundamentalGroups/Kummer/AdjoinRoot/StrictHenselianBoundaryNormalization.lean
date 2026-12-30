/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.BoundarySectionCoordinateTransport
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.MarkedCurveOpenChart
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.StrictHenselianCoverSplitting

/-! # Normalization at a finite étale boundary over a strictly Henselian base -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- Every point of a finite étale scheme over a strictly Henselian local
base belongs to the image of an actual open section. -/
theorem exists_openSection_of_finiteEtale_strictHenselian
    {B : CommRingCat.{u}} [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    {D : Scheme.{u}} (d : D ⟶ Spec B) [IsFiniteEtale d] (z : D) :
    ∃ v : Spec B ⟶ D, IsOpenImmersion v ∧ v ≫ d = 𝟙 _ ∧ z ∈ Set.range v := by
  let : IsAffine D := isAffine_of_isAffineHom d
  let A := Γ(D, ⊤)
  let b : B ⟶ A := Spec.preimage (D.isoSpec.inv ≫ d)
  have hb : Spec.map b = D.isoSpec.inv ≫ d := Spec.map_preimage _
  let : Algebra B A := b.hom.toAlgebra
  let : Module.Finite B A := by
    rw [← RingHom.finite_algebraMap]
    exact (IsFinite.SpecMap_iff b).mp (hb.symm ▸ inferInstanceAs (IsFinite (D.isoSpec.inv ≫ d)))
  have hEt : b.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale) (φ := b)).mp
    (hb.symm ▸ inferInstanceAs (Etale (D.isoSpec.inv ≫ d)))
  let : Algebra.Etale B A := hEt.toAlgebra
  obtain ⟨e, _⟩ := exists_finiteEtale_strictHenselian_algEquiv_pi B A
  let k := IsLocalRing.ResidueField B
  let J := PrimeSpectrum (k ⊗[B] A)
  let : IsArtinianRing (k ⊗[B] A) := IsArtinianRing.of_finite k _
  let : Finite J := inferInstanceAs (Finite (PrimeSpectrum (k ⊗[B] A)))
  let R : J → CommRingCat := fun _ => B
  let c := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op ≪≫ D.isoSpec.symm
  let E := asIso (sigmaSpec R) ≪≫ c
  obtain ⟨⟨i, t⟩, ht⟩ := (sigmaMk (fun i => Spec (R i))).surjective (E.inv z)
  let v := Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : J => B) i)) ≫ c.hom
  have hv : v = Sigma.ι (fun i => Spec (R i)) i ≫ E.hom := by
    change _ ≫ c.hom = Sigma.ι _ i ≫ sigmaSpec R ≫ c.hom
    rw [ι_sigmaSpec_assoc]
  refine ⟨v, inferInstance, ?_, ⟨t, ?_⟩⟩
  · change (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : J => B) i)) ≫
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫ D.isoSpec.inv) ≫ d = _
    rw [Category.assoc, Category.assoc, ← hb, ← Spec.map_comp, ← Spec.map_comp,
      Spec.map_eq_id]
    ext a
    exact congrFun (e.commutes a) i
  · rw [hv, Scheme.Hom.comp_apply, ← sigmaMk_mk, ht]
    exact congrArg (fun f : D ⟶ D => f z) E.inv_hom_id

/-- A finite étale boundary on a smooth relative curve admits a section
coordinate at each point, using its closed immersion into the curve. -/
theorem hasBoundarySectionCoordinate_of_finiteEtale
    {B : CommRingCat.{u}} [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    {X : Scheme.{u}} (f : X ⟶ Spec B) [SmoothOfRelativeDimension 1 f]
    (I : X.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ f)] {x : X}
    (hx : x ∈ I.support) : hasBoundarySectionCoordinate f I x := by
  obtain ⟨z, rfl⟩ := (show x ∈ Set.range I.subschemeι from I.range_subschemeι.symm ▸ hx)
  obtain ⟨v, hv, hsec, ⟨t, rfl⟩⟩ :=
    exists_openSection_of_finiteEtale_strictHenselian (I.subschemeι ≫ f) z
  let : IsOpenImmersion v := hv
  let ε := v ≫ I.subschemeι
  let bad : Set X := I.subschemeι '' (Set.range v)ᶜ
  have hbad : IsClosed bad :=
    I.subschemeι.isClosedEmbedding.isClosedMap _ v.isOpenEmbedding.isOpen_range.isClosed_compl
  let W : X.Opens := ⟨badᶜ, hbad.isOpen_compl⟩
  have hvW (a : I.subscheme) : I.subschemeι a ∈ W ↔ a ∈ Set.range v := by
    change I.subschemeι a ∉ I.subschemeι '' (Set.range v)ᶜ ↔ _
    constructor
    · intro h
      by_contra ha
      exact h ⟨a, ha, rfl⟩
    · rintro ha ⟨b, hb, hab⟩
      exact hb (I.subschemeι.isClosedEmbedding.injective hab ▸ ha)
  have hW : ε (IsLocalRing.closedPoint B) ∈ W :=
    (hvW _).mpr ⟨_, rfl⟩
  have hε : ε ≫ f = 𝟙 _ := Category.assoc v I.subschemeι f |>.trans hsec
  obtain ⟨A, g, q, j, hj, hjW, hg, hbase, hqε, hq⟩ :=
    exists_etale_affineOpen_section_coordinate_inside B f ε hε W hW
  let : IsOpenImmersion j := hj
  have hqj : Spec.map q ≫ j = ε := hqε.w.trans (Category.id_comp _)
  have hmem : I.subschemeι (v t) ∈ Set.range j :=
    ⟨Spec.map q t, congrArg (fun φ : Spec B ⟶ X => φ t) hqj⟩
  have hSquare : IsPullback (Spec.map q) v j I.subschemeι := by
    apply IsPullback.mk' hqj (fun _ _ _ _ h => (cancel_mono v).mp h)
    intro T a b hab
    have hrange : Set.range b ⊆ Set.range v := by
      rintro _ ⟨y, rfl⟩
      apply (hvW _).mp
      apply hjW
      exact ⟨a y, congrArg (fun φ : T ⟶ X => φ y) hab⟩
    let l := IsOpenImmersion.lift v b hrange
    have hl : l ≫ v = b := IsOpenImmersion.lift_fac _ _ _
    have heq : a ≫ j = l ≫ ε := by rw [← Category.assoc l v, hl, hab]
    obtain ⟨m, hm, hm'⟩ := hqε.exists_lift a l heq
    rw [Category.comp_id] at hm'
    exact ⟨m, hm, (congrArg (fun k => k ≫ v) hm').trans hl⟩
  exact hasBoundarySectionCoordinate_of_chart f I j hmem g hg hbase q v hsec hSquare hq

/-- The prime-to-residue-characteristic generic normalization of the curve has
smooth proper compactification and finite étale reduced boundary. -/
theorem smooth_proper_and_finiteEtale_normalization_of_finiteEtale_boundary
    (B : CommRingCat.{u}) [IsDomain B] [CharZero B] [IsRegularRing B]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    (X : Scheme.{u}) [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (L : Type u) [Field L] [Algebra X.functionField L] [FiniteDimensional X.functionField L]
    [IsGalois X.functionField L]
    (f : X ⟶ Spec B) [SmoothOfRelativeDimension 1 f] [IsProper f]
    (I : X.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ f)] (O : X.Opens)
    (hO : (O : Set X) = (I.support : Set X)ᶜ)
    (hUnit : IsUnit ((Module.finrank X.functionField L : ℕ) : B)) :
    let n := (X.genericExtensionMorphism L).fromNormalization
    Etale (pullback.fst O.ι n) →
      Smooth (n ≫ f) ∧ IsProper (n ≫ f) ∧
        IsFiniteEtale ((I.comap n).radical.subschemeι ≫ n ≫ f) := by
  let : Smooth f := SmoothOfRelativeDimension.smooth (n := 1) f
  exact smooth_proper_and_finiteEtale_genericNormalization B X L f I O hO
    (fun _ hx => hasBoundarySectionCoordinate_of_finiteEtale f I hx) hUnit

end EtaleFundamentalGroups.Kummer
