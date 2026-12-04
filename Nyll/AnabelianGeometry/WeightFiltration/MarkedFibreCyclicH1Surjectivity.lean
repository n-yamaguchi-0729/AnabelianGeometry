/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.KummerCoefficientCoordinates
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedKummerProperCorrection
public import Nyll.AnabelianGeometry.WeightFiltration.BalancedGeometricResidueLift

/-! # Lifting cyclic classes on a marked fibre by their actual residues -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory Limits
open NeronModelInfra GoodReductionJacobian Scheme.Modules
open EtaleFundamentalGroups.Kummer
open EtaleFundamentalGroups.Cohomology EtaleFundamentalGroups.Inertia
open scoped BigOperators

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- On an original marked fibre, lifting all balanced residue vectors and
the unramified classes lifts every finite cyclic class. The same statement
applies to the geometric generic and closed fibres. -/
theorem marked_constantCohomologyPullback_cyclic_surjective_of_residues
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    (M : CurveModel K F) (n : ℕ+) (hn : IsUnit ((n : ℕ) : K))
    {X U T : Scheme} [IsIntegral X] [IsNormalIntegral X] [CompactSpace X]
    [ConnectedSpace U] [ConnectedSpace T]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (g : X ⟶ U) (q : U ⟶ T) (z : M.C ⟶ T) (hSq : g ≫ q = j ≫ z)
    {ι : Type} [Fintype ι] (v : ι → M.openBoundaryPlaces j) (hv : Function.Bijective v)
    (B : AddCommGrpCat) [Finite B]
    (eBC : B ≅ AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K)))
    (hProper : Function.Surjective (constantCohomologyPullback z B 1))
    (hResidues : ∀ ρ : ι → ZMod (n : ℕ), ∑ i, ρ i = 0 →
      ∃ a : Sheaf.H ((constantSheaf U.smallEtaleTopology AddCommGrpCat).obj B) 1,
        ∀ i, finiteResidue M n j hj hn x
          (Sheaf.H.map ((constantSheaf X.smallEtaleTopology AddCommGrpCat).map eBC.hom) 1
            (constantCohomologyPullback g B 1 a)) (v i) = ρ i) :
    Function.Surjective
      (constantCohomologyPullback g (AddCommGrpCat.of (ZMod (n : ℕ))) 1) := by
  let C := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K))
  let A := AddCommGrpCat.of (ZMod (n : ℕ))
  let eAC : A ≅ C := (primeToRootsCoordinate K ⟨n, hn⟩).toAddCommGrpIso
  let eAB : A ≅ B := eAC ≪≫ eBC.symm
  let H (Y : Scheme) := constantSheaf Y.smallEtaleTopology AddCommGrpCat ⋙
    Sheaf.functorH Y.smallEtaleTopology 1
  let E := ((H X).mapIso eAC).addCommGroupIsoToAddEquiv
  intro a₀
  let b : FiniteKummerH1 K X n := E a₀
  let residue := finiteResidue M n j hj hn x
  let ρ : ι → ZMod (n : ℕ) := fun i ↦ residue b (v i)
  let eBoundary := Equiv.ofBijective v hv
  let : Fintype (M.openBoundaryPlaces j) := Fintype.ofEquiv ι eBoundary
  have hρ : ∑ i, ρ i = 0 :=
    (eBoundary.sum_comp (residue b)).trans (sum_finiteResidue_eq_zero M n j hj hn x b)
  obtain ⟨a, ha⟩ := hResidues ρ hρ
  have hres : residue b = residue
      (Sheaf.H.map ((constantSheaf X.smallEtaleTopology AddCommGrpCat).map eBC.hom) 1
        (constantCohomologyPullback g B 1 a)) := by
    funext w
    obtain ⟨i, rfl⟩ := hv.2 w
    exact (ha i).symm
  obtain ⟨a', ha'⟩ :=
    exists_relativeKummerClass_lift_of_matchedResidues
      M n hn j hj x g q z hSq B eBC hProper a b hres
  let aA := Sheaf.H.map ((constantSheaf U.smallEtaleTopology AddCommGrpCat).map eAB.inv) 1 a'
  have hA :
      Sheaf.H.map ((constantSheaf U.smallEtaleTopology AddCommGrpCat).map eAB.hom) 1 aA = a' := by
    let E₀ := (constantSheaf U.smallEtaleTopology AddCommGrpCat).mapIso eAB
    have h := congrArg (fun f ↦ Sheaf.H.map f 1 a') E₀.inv_hom_id
    exact (Sheaf.H.map_comp_apply E₀.inv E₀.hom a').symm.trans
      (h.trans (Sheaf.H.map_id_apply a'))
  refine ⟨aA, E.injective ?_⟩
  have hcomp : eAB.hom ≫ eBC.hom = eAC.hom := by
    simp only [eAB, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change Sheaf.H.map ((constantSheaf X.smallEtaleTopology AddCommGrpCat).map eAC.hom) 1
    (constantCohomologyPullback g A 1 aA) = b
  rw [← hcomp, Functor.map_comp, Sheaf.H.map_comp_apply,
    constantCohomologyPullback_naturality g A B eAB.hom, hA]
  exact ha'

/-- The actual cyclic class of either chosen geometric marked fibre is a
cohomological pullback from the common original family. -/
theorem markedFibre_constantCohomologyPullback_cyclic_surjective
    {R : Type} [CommRing R] [IsDomain R] [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    {C : Scheme} {c : C ⟶ Spec (.of R)}
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (hPic : RelPicard.RepresentsRelSubPic c ε (RelPicard.algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    {ι : Type} [Finite ι] (i₀ : ι)
    (m : ι → SchemeHomOver (𝟙 (Spec (.of R))) c)
    (n : ℕ+) (hnR : IsUnit ((n : ℕ) : R)) [Finite (rootsOfUnity (n : ℕ) R)]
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
    (hv : ∀ b i, (v b i).val = (M b).placeOfPoint (y b i))
    (b₀ : Bool) (hBoundary : Function.Bijective (v b₀))
    [Algebra.EssFiniteType (K b₀) (F b₀)] [IsCurveOver (K b₀) (F b₀)] :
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
        Function.Surjective (constantCohomologyPullback (z b₀) B 1) →
        Function.Surjective
          (constantCohomologyPullback (g b₀) (AddCommGrpCat.of (ZMod (n : ℕ))) 1) := by
  intro t T I U hSep hConn q hAvoid g z hSq hBase hMarks B hProper
  let : Fintype ι := Fintype.ofFinite ι
  let C := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) (K b₀)))
  let eBC : B ≅ C := (μ b₀).toAdditive.toAddCommGrpIso
  let hn : IsUnit ((n : ℕ) : K b₀) := map_natCast (e b₀) (n : ℕ) ▸ hnR.map (e b₀)
  let Ω := SeparableClosure (X b₀).functionField
  let x := Spec.algebraMap (X b₀).functionField Ω ≫ (X b₀).fromSpecStalk (genericPoint (X b₀))
  apply marked_constantCohomologyPullback_cyclic_surjective_of_residues
    (M b₀) n hn (j b₀) (hj b₀) x (g b₀) q (z b₀) (hSq b₀)
    (v b₀) hBoundary B eBC hProper
  intro ρ hρ
  obtain ⟨a, ha⟩ := exists_relativeKummerClass_with_balancedGeometricResidues
    hPic i₀ m n hnR ρ hρ K F M X j hj e μ hμ p hp y hy v hv q hAvoid g z hSq hBase hMarks
  exact ⟨a, ha b₀⟩

end AnabelianGeometry.WeightFiltration
