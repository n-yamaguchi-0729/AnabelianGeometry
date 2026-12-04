/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.KummerSignedFibreClass
public import Nyll.JacobianVarieties.Kummer.BalancedHorizontalRootLift
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId

/-! # One relative Kummer class with prescribed residues on both geometric fibres -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory Limits TopologicalSpace MonoidalCategory
open NeronModelInfra GoodReductionJacobian Scheme.Modules
open EtaleFundamentalGroups.Kummer EtaleFundamentalGroups.Cohomology
open scoped BigOperators

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

private theorem pointProduct_isInvertible
    {K F : Type} [Field K] [Field F] [Algebra K F] (M : CurveModel K F)
    {ι : Type} (p : ι → SchemeHomOver (𝟙 (Spec (.of K))) M.toBase) (d : List ι) :
    ((d.map fun i ↦ (p i).val.ker).prod).IsInvertible := by
  induction d with
  | nil => simpa only [List.map_nil, List.prod_nil, Scheme.IdealSheafData.one_eq_top] using
      (Scheme.IdealSheafData.isInvertible_top (X := M.C))
  | cons i d ih =>
    rw [List.map_cons, List.prod_cons]
    exact (Scheme.Hom.isInvertible_ker_of_comp_eq_id (p i).val (p i).property).mul ih

private theorem cartierMultiplicity_of_horizontalProduct
    {K F : Type} [Field K] [Field F] [Algebra K F] (M : CurveModel K F)
    {ι : Type} [DecidableEq ι] (p : ι → SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    [∀ i, IsClosedImmersion (p i).val]
    (hp : Function.Injective (fun i ↦ (p i).val (IsLocalRing.closedPoint K)))
    (I : M.C.IdealSheafData) (hI : I.IsInvertible) (d : List ι)
    (hEq : I = (d.map fun i ↦ (p i).val.ker).prod)
    (y : closedPoints M.C) (i : ι) (hy : y.val = (p i).val (IsLocalRing.closedPoint K)) :
    M.cartierMultiplicity I hI y = (d.map fun j ↦ if j = i then 1 else 0).sum := by
  subst I
  exact M.cartierMultiplicity_pointKernelProduct (fun i ↦ (p i).val) hp d i y hy hI

/-- A prescribed balanced vector on the marked geometric points is lifted by one
actual finite-coefficient class of the punctured family. Both fibre classes are
its literal cohomological pullbacks with the actual coefficient identifications. -/
theorem exists_relativeKummerClass_with_balancedGeometricResidues
    {R : Type} [CommRing R] [IsDomain R] [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    {C : Scheme} {c : C ⟶ Spec (.of R)}
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (hPic : RelPicard.RepresentsRelSubPic c ε (RelPicard.algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    {ι : Type} [Fintype ι] (i₀ : ι)
    (m : ι → SchemeHomOver (𝟙 (Spec (.of R))) c)
    (n : ℕ+) (hnR : IsUnit ((n : ℕ) : R)) [Finite (rootsOfUnity (n : ℕ) R)]
    (ρ : ι → ZMod (n : ℕ)) (hρ : ∑ i, ρ i = 0)
    (K F : Bool → Type) [∀ b, Field (K b)] [∀ b, IsAlgClosed (K b)] [∀ b, Field (F b)]
    [∀ b, Algebra (K b) (F b)]
    (M : ∀ b, CurveModel (K b) (F b)) (X : Bool → Scheme)
    [∀ b, IsIntegral (X b)] [∀ b, IsNormalIntegral (X b)] [∀ b, CompactSpace (X b)]
    (j : ∀ b, X b ⟶ (M b).C) [∀ b, IsOpenImmersion (j b)]
    (hj : ∀ b, DenseRange (j b))
    (e : ∀ b, R →+* K b) (μ : ∀ b, rootsOfUnity (n : ℕ) R ≃* rootsOfUnity (n : ℕ) (K b))
    (hμ : ∀ b ζ, μ b ζ = restrictRootsOfUnity (e b) (n : ℕ) ζ)
    (p : ∀ b, ι → SchemeHomOver (𝟙 (Spec (.of (K b)))) (M b).toBase)
    [∀ b i, IsClosedImmersion (p b i).val]
    (hp : ∀ b, Function.Injective (fun i ↦ (p b i).val (IsLocalRing.closedPoint (K b))))
    (y : ∀ b, ι → closedPoints (M b).C)
    (hy : ∀ b i, (y b i).val = (p b i).val (IsLocalRing.closedPoint (K b)))
    (v : ∀ b, ι → (M b).openBoundaryPlaces (j b))
    (hv : ∀ b i, (v b i).val = (M b).placeOfPoint (y b i)) :
    let t := 𝟙 (Spec (.of R))
    let T := pullback c t
    let I (i : ι) := (RelEffCartierDiv.ofPoint c (m i).val (m i).property).I
    ∀ {U : Scheme} [U.IsSeparated] [ConnectedSpace U] (q : U ⟶ T),
      (∀ w : U, ∀ i, q w ∉ (I i).support) →
      ∀ (g : ∀ b, X b ⟶ U) (z : ∀ b, (M b).C ⟶ T),
        (∀ b, g b ≫ q = j b ≫ z b) →
        (∀ b, g b ≫ (q ≫ pullback.snd c t) =
          (j b ≫ (M b).toBase) ≫ Spec.map (CommRingCat.ofHom (e b))) →
        (∀ b i, (I i).comap (z b) = (p b i).val.ker) →
        let B := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) R))
        ∃ a : Sheaf.H ((constantSheaf U.smallEtaleTopology AddCommGrpCat).obj B) 1,
          ∀ b i, let Ω := SeparableClosure (X b).functionField
            let x := Spec.algebraMap (X b).functionField Ω ≫
              (X b).fromSpecStalk (genericPoint (X b))
            let B₁ := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) (K b)))
            let C₁ : B ⟶ B₁ := AddCommGrpCat.ofHom (μ b).toMonoidHom.toAdditive
            let a₁ := Sheaf.H.map ((constantSheaf (X b).smallEtaleTopology AddCommGrpCat).map C₁) 1
              (constantCohomologyPullback (g b) B 1 a)
            let hn := show IsUnit ((n : ℕ) : K b) by simpa only [map_natCast] using hnR.map (e b)
            finiteResidue (M b) n (j b) (hj b) hn x a₁ (v b i) = ρ i := by
  classical
  intro t T I U hSep hConn q hAvoid g z hSq hBase hMarks B
  let cU := q ≫ pullback.snd c t
  obtain ⟨l, hI, hJ, ⟨L, _, ⟨β⟩⟩, hCount⟩ :=
    hPic.exists_tensorRoot_for_balancedResidueVector i₀ m n hnR ρ hρ
  let I₁ := (l.map fun p ↦ I p.1).prod
  let I₂ := (l.map fun p ↦ I p.2).prod
  have hAvoidProduct (d : List ι) (x : U) : q x ∉ ((d.map I).prod).support := by
    induction d with
    | nil =>
      rw [List.map_nil, List.prod_nil, Scheme.IdealSheafData.one_eq_top,
        Scheme.IdealSheafData.support_top]
      exact fun h => h.elim
    | cons i d ih =>
      rw [List.map_cons, List.prod_cons, Scheme.IdealSheafData.support_mul]
      change ¬ (q x ∈ (I i).support ∨ q x ∈ ((d.map I).prod).support)
      exact fun h ↦ h.elim (hAvoid x i) ih
  have hAvoid₁ (x : U) : q x ∉ I₁.support := by
    simpa only [I₁, I₂, List.map_map, Function.comp_def] using hAvoidProduct (l.map Prod.fst) x
  have hAvoid₂ (x : U) : q x ∉ I₂.support := by
    simpa only [I₁, I₂, List.map_map, Function.comp_def] using hAvoidProduct (l.map Prod.snd) x
  have hProd (b : Bool) (d : List ι) : ((d.map I).prod).comap (z b) =
      (d.map fun i ↦ (p b i).val.ker).prod := by
    rw [Scheme.IdealSheafData.comap_listProd]
    simp only [List.map_map, Function.comp_def, hMarks]
  have hProd₁ (b : Bool) : I₁.comap (z b) =
      ((l.map Prod.fst).map fun i ↦ (p b i).val.ker).prod := by
    simpa only [I₁, I₂, List.map_map, Function.comp_def] using hProd b (l.map Prod.fst)
  have hProd₂ (b : Bool) : I₂.comap (z b) =
      ((l.map Prod.snd).map fun i ↦ (p b i).val.ker).prod := by
    simpa only [I₁, I₂, List.map_map, Function.comp_def] using hProd b (l.map Prod.snd)
  let hI₁ (b : Bool) : (I₁.comap (z b)).IsInvertible :=
    (hProd₁ b).symm ▸ pointProduct_isInvertible (M b) (p b) (l.map Prod.fst)
  let hI₂ (b : Bool) : (I₂.comap (z b)).IsInvertible :=
    (hProd₂ b).symm ▸ pointProduct_isInvertible (M b) (p b) (l.map Prod.snd)
  let τ := signedCartierPunctureTrivialization q hI hJ β hAvoid₁ hAvoid₂
  obtain ⟨V, s, d, u, hmem, hs, hrad, _, hrel⟩ :=
    exists_affineKummerFrameData (L.isInvertible.pullback q) (n : ℕ) τ
  let G : AffineKummerChartData U (n : ℕ) := ⟨V, hmem, u, d, hrel⟩
  obtain ⟨W, sc, hOne, hMul, hW⟩ := G.exists_commonDeckCover_with_cartesianRootCharts cU n.pos hnR
  let b₀ : Bool := false
  let Ω₀ := SeparableClosure (X b₀).functionField
  let r₀ := (X b₀).fromSpecStalk (genericPoint (X b₀))
  let basePoint₀ := Spec.algebraMap (X b₀).functionField Ω₀ ≫ r₀
  let hn (b : Bool) : IsUnit ((n : ℕ) : K b) := by
    simpa only [map_natCast] using hnR.map (e b)
  obtain ⟨w₀, _, a₀, ha₀, hsc₀⟩ := (M b₀).exists_nativeSignedFibreChart (j b₀) (hj b₀) n q cU
    hI hJ L.isInvertible β hAvoid₁ hAvoid₂ (g b₀) (z b₀) (hSq b₀) (hI₁ b₀) (hI₂ b₀)
    (e b₀) (hBase b₀) (μ b₀) (hμ b₀) G s hs hrad W sc hW
  have hNonzero : (j b₀).functionFieldMap (hj b₀) ((M b₀).ffEquiv (w₀.val : F b₀)) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero _).mpr w₀.val.ne_zero)
  obtain ⟨a, ha⟩ := exists_relativeSignedClass_of_fibreChart (Ω := Ω₀) (hn b₀) (g b₀) r₀ (μ b₀)
    (baseToFunctionField (j b₀ ≫ (M b₀).toBase)) W sc hOne hMul _ hNonzero a₀ ha₀ hsc₀
  refine ⟨a, ?_⟩
  intro b i Ω x B₁ C₁ a₁ hnb
  have hRes := finiteResidue_pullbackRelativeSignedDeckClass (M b) (j b) (hj b) n (hn b) q cU
    hI hJ L.isInvertible β hAvoid₁ hAvoid₂ (g b) (z b) (hSq b) (hI₁ b) (hI₂ b)
    (e b) (hBase b) (μ b) (hμ b) G s hs hrad W sc hW (basePoint₀ ≫ g b₀) a ha
    (v b i) (y b i) (hv b i)
  rw [cartierMultiplicity_of_horizontalProduct (M b) (p b) (hp b) _ (hI₁ b)
      (l.map Prod.fst) (hProd₁ b) _ i (hy b i),
    cartierMultiplicity_of_horizontalProduct (M b) (p b) (hp b) _ (hI₂ b)
      (l.map Prod.snd) (hProd₂ b) _ i (hy b i)] at hRes
  refine hRes.trans ?_
  simpa only [List.map_map, Function.comp_def] using hCount i

end AnabelianGeometry.WeightFiltration
