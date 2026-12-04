/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedFibreCyclicH1Surjectivity
public import Nyll.EtaleFundamentalGroups.GaloisCovers.RelativeMarkedFibreBoundary
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1IsomorphismPullback

/-! # Lifting cyclic classes to the original marked family -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory Limits
open EtaleFundamentalGroups EtaleFundamentalGroups.Cohomology
open NeronModelInfra GoodReductionJacobian

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- Lifting classes on the original proper fibres gives the cyclic lifting on
both literal marked-open fibres, with no choice of a new boundary. -/
theorem markedRelative_constantCohomologyPullback_cyclic_surjective_of_rootLabels
    {R : Type} [CommRing R] [IsDomain R] [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    {C : Scheme} [ConnectedSpace C] {c : C ⟶ Spec (.of R)}
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (hPic : RelPicard.RepresentsRelSubPic c ε (RelPicard.algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    {I : Type} [Finite I] (i₀ : I) (m : I → SchemeHomOver (𝟙 (Spec (.of R))) c)
    (hDistinct : ∀ i k, i ≠ k → Disjoint (Set.range (m i).val) (Set.range (m k).val))
    {U : Scheme} [U.IsSeparated] [ConnectedSpace U]
    (l : U ⟶ C) [IsOpenImmersion l] [QuasiCompact l]
    (hRange : (Set.range l)ᶜ = ⋃ i, Set.range (m i).val)
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : R)) [Finite (rootsOfUnity (n : ℕ) R)]
    (K : Bool → Type) [∀ b, Field (K b)] [∀ b, IsAlgClosed (K b)]
    (e : ∀ b, R →+* K b) (μ : ∀ b, rootsOfUnity (n : ℕ) R ≃* rootsOfUnity (n : ℕ) (K b))
    (hμ : ∀ b ζ, μ b ζ = restrictRootsOfUnity (e b) (n : ℕ) ζ) :
    let s (b : Bool) := Spec.map (CommRingCat.ofHom (e b))
    let X (b : Bool) := pullback (s b) (l ≫ c)
    let B := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) R))
    let A := AddCommGrpCat.of (ZMod (n : ℕ))
    (∀ b, Nonempty (X b : Scheme)) →
    (∀ b, Function.Surjective (constantCohomologyPullback (pullback.fst c (s b)) B 1)) →
    ∀ b, Function.Surjective (constantCohomologyPullback (pullback.snd (s b) (l ≫ c)) A 1) := by
  intro s X B A hX hProper
  let : ∀ b, PerfectField (K b) := fun _ ↦ inferInstance
  let : ∀ b, Nonempty (X b : Scheme) := hX
  let C' (b : Bool) := pullback c (s b)
  let c' (b : Bool) := pullback.snd c (s b)
  let : ∀ b, IsIntegral (C' b : Scheme) :=
    fun b ↦ GeometricallyIntegral.isIntegral_of_subsingleton (c' b)
  let F (b : Bool) : Type := (C' b).functionField
  let : ∀ b, Field (F b) := fun _ ↦ inferInstance
  let : ∀ b, Algebra (K b) (F b) := fun b ↦ (baseToFunctionField (c' b)).toAlgebra
  have hModel (b : Bool) := exists_relativeGeometricFibreOpenCurveModel c l (s b)
  let : ∀ b, Algebra.EssFiniteType (K b) (F b) := fun b ↦ (hModel b).1
  let : ∀ b, IsCurveOver (K b) (F b) := fun b ↦ (hModel b).2.1
  choose M a j hIntegral hNormal hCompact hOpen hj ha hj₁ hj₂
    using fun b ↦ (hModel b).2.2
  let : ∀ b, IsIntegral (X b : Scheme) := hIntegral
  let : ∀ b, IsNormalIntegral (X b : Scheme) := hNormal
  let : ∀ b, CompactSpace (X b : Scheme) := hCompact
  let : ∀ b, IsOpenImmersion (j b) := hOpen
  let t := 𝟙 (Spec (.of R))
  let π := pullback.fst c t
  let q : U ⟶ pullback c t := l ≫ inv π
  let g (b : Bool) : X b ⟶ U := pullback.snd (s b) (l ≫ c)
  let r (b : Bool) : (M b).C ⟶ C := (a b).hom ≫ pullback.fst c (s b)
  let z (b : Bool) : (M b).C ⟶ pullback c t := r b ≫ inv π
  have hLabels (b : Bool) := exists_relativeMarkedFibreBoundaryLabels c l
    (fun i ↦ (m i).val) (fun i ↦ (m i).property) hDistinct hRange
    (s b) (M b) (a b) (ha b) (j b) (hj₁ b) (hj₂ b)
  choose p y v hClosed hp hy hv hMarks using hLabels
  let : ∀ b i, IsClosedImmersion (p b i).val := hClosed
  have hAvoid (w : U) (i : I) :
      q w ∉ (RelEffCartierDiv.ofPoint c (m i).val (m i).property).I.support :=
    markedOpen_avoids_relativeCartierSupport c l (m i).val (m i).property
      (fun x hx ↦
        (show l x ∈ (Set.range l)ᶜ from
          hRange.symm ▸ Set.mem_iUnion.mpr ⟨i, hx⟩) ⟨x, rfl⟩) w
  have hSq (b : Bool) : g b ≫ q = j b ≫ z b := by
    change g b ≫ l ≫ inv π = j b ≫ (a b).hom ≫ pullback.fst c (s b) ≫ inv π
    simpa only [Category.assoc] using congrArg (· ≫ inv π) (hj₁ b).symm
  have hπ : inv π ≫ pullback.snd c t = c := by
    rw [IsIso.inv_comp_eq]
    simpa only [t, Category.comp_id] using (pullback.condition (f := c) (g := t)).symm
  have hBase (b : Bool) :
      g b ≫ q ≫ pullback.snd c t = (j b ≫ (M b).toBase) ≫ s b := by
    change g b ≫ (l ≫ inv π) ≫ pullback.snd c t = _
    rw [Category.assoc l, hπ, hj₂ b]
    exact (pullback.condition (f := s b) (g := l ≫ c)).symm
  let : ConnectedSpace (pullback c t : Scheme) :=
    (asIso π).hom.homeomorph.connectedSpace_iff.mpr inferInstance
  have hProper' (b : Bool) : Function.Surjective (constantCohomologyPullback (z b) B 1) := by
    let x := Spec.algebraMap (M b).C.functionField (SeparableClosure (M b).C.functionField) ≫
      (M b).C.fromSpecStalk (genericPoint (M b).C)
    have hz : z b ≫ (asIso π).hom = (a b).hom ≫ pullback.fst c (s b) := by
      change (r b ≫ inv π) ≫ π = r b
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact constantFiniteH1Pullback_surjective_of_iso_square
      (a b) (asIso π) x B (z b) (pullback.fst c (s b)) hz (hProper b)
  intro b
  exact markedFibre_constantCohomologyPullback_cyclic_surjective hPic i₀ m n hn
    K F M X j hj e μ hμ p hp y hy (fun b i ↦ v b i) hv b (v b).bijective
    q hAvoid g z hSq hBase hMarks (hProper' b)

end AnabelianGeometry.WeightFiltration
