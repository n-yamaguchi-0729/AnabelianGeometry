/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.FullConstantBoundaryDomination
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperCoverGrowth
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianCoverNormalDomination
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RecoveredCoverGeometricIntegrality
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ThreeStepOpenRestriction
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantFieldInclusionFiberPoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.DescendedCoverKernelImage
public import Nyll.EtaleFundamentalGroups.Pi1.FiniteEtale.GaloisCategory
public import Nyll.SchemeTheory.Pi1.FiniteEtale.Basic

/-!
# Arithmetic normal covers with enough boundary over their full constants

An actual geometrically abelian proper cover with three omitted places
descends to finite constants and admits arithmetic normal domination. Its
normal cover still contains the original geometric commutator. The actual
full-constant component dominates the recovered growth cover, hence retains
at least three omitted points; counting all old-constant components is not
used. Every structural and generic-source map belongs to the original
covering scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

/-- An actual abelian geometric growth cover yields an arithmetic normal
proper cover with at least three boundary points over its own full constants.
Its actual pointed subgroup comes from the original arithmetic three-step
quotient and contains the intrinsic first geometric kernel. -/
theorem exists_normal_cover_three_boundary_of_abelian_geometric_model_of_perfectField
    (k κ : Type) [Field k] [PerfectField k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    [ConnectedSpace (show Scheme from Limits.pullback (Spec.algebraMap k κ) c)]
    (U : C.Opens) (hU : (U : Set C).Nonempty)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) c)
    {F : Type} [Field F] [Algebra κ F] (M : CurveModel κ F)
    (d : M.C ⟶ Limits.pullback (Spec.algebraMap k κ) c) [IsFiniteEtale d]
    (hd : d ≫ Limits.pullback.fst (Spec.algebraMap k κ) c = M.toBase)
    [IsGalois (AlgebraicGeometry.FiniteEtale.mk d)]
    [IsMulCommutative (Aut (AlgebraicGeometry.FiniteEtale.mk d))]
    (w : (AlgebraicGeometry.FiniteEtale.fiber xi).obj
      (AlgebraicGeometry.FiniteEtale.mk d))
    (hcount : 3 ≤ Nat.card
      (M.openBoundaryPlaces ((d ≫ Limits.pullback.snd (Spec.algebraMap k κ) c) ⁻¹ᵁ U).ι)) :
    ∃ (B : AlgebraicGeometry.FiniteEtale C) (_ : IsGalois B)
      (y : (AlgebraicGeometry.FiniteEtale.fiber
        (xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c)).obj B),
      arithmeticFirstKernel
        (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ c
          (xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c)).toMonoidHom.ker ≤
        MulAction.stabilizer π₁ᵉᵗ(xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c) y ∧
      (∃ H : OpenNormalSubgroup (ArithmeticThreeStepQuotient
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ c
            (xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c)).toMonoidHom.ker),
        H.toSubgroup.comap (arithmeticThreeStepMk
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ c
            (xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c)).toMonoidHom.ker).toMonoidHom =
            MulAction.stabilizer π₁ᵉᵗ(xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c) y ∧
        arithmeticFirstKernel (arithmeticThreeStepProjection
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ c
            (xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c))).toMonoidHom.ker ≤
          H.toSubgroup) ∧
      ∃ (hBIntegral : IsIntegral B.left),
        let : IsIntegral B.left := hBIntegral
        let cB : B.left ⟶ Spec (.of k) := B.hom ≫ c
        let : Algebra k B.left.functionField := (baseToFunctionField cB).toAlgebra
        let E := algebraicClosure k B.left.functionField
        Module.Finite k E ∧ ∃ (cE : B.left ⟶ Spec (.of E)) (σ : E →ₐ[k] κ),
          cE ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) = B.hom ≫ c ∧
          IsProper cE ∧ SmoothOfRelativeDimension 1 cE ∧ GeometricallyIntegral cE ∧
          B.left.fromSpecStalk (genericPoint B.left) ≫ cE =
            Spec.map (CommRingCat.ofHom (algebraMap E B.left.functionField)) ∧
          let : Algebra E κ := σ.toRingHom.toAlgebra
          3 ≤ Nat.card (GeometricBoundaryPoint E κ cE (B.hom ⁻¹ᵁ U).ι) := by
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated c
  let W := AlgebraicGeometry.FiniteEtale.mk d
  have hMIntegral : IsIntegral M.C := M.isIntegral
  have : IsIntegral W.left := hMIntegral
  obtain ⟨L, hfiniteL, N, ⟨rec⟩, B, hB, y, t, ht, hfirst, H, hH, hHfirst⟩ :=
    AlgebraicGeometry.FiniteEtale.exists_normal_domination_of_abelian_geometric_cover
      k κ C c xi W w
  have : FiniteDimensional k L := hfiniteL
  have : IsGalois B := hB
  let φ := Spec.algebraMap k L
  let ψ := Spec.algebraMap L κ
  let nmap : N.left ⟶ Limits.pullback φ c := N.hom
  let cL : N.left ⟶ Spec (.of L) := nmap ≫ Limits.pullback.fst φ c
  let a : N.left ⟶ C := nmap ≫ Limits.pullback.snd φ c
  have : IsFiniteEtale φ :=
    AlgebraicGeometry.FiniteEtale.constantField_specMap_isFiniteEtale k L
  have : IsFiniteEtale nmap := N.prop
  have : IsFiniteEtale a := by dsimp only [a]; infer_instance
  have : IsProper cL := by dsimp only [cL]; infer_instance
  have : SmoothOfRelativeDimension 1 cL :=
    smoothOfRelativeDimension_comp 0 1 nmap (Limits.pullback.fst φ c)
  let A := AlgebraicGeometry.FiniteEtale.mk a
  obtain ⟨_, R0, _, hR, _, _, _⟩ :=
    AlgebraicGeometry.FiniteEtale.recoveredCover_arithmeticKernel_image
      k κ C c xi W w L N rec
  let R : Limits.pullback ψ cL ≅ M.C := R0
  have hgeomL : GeometricallyIntegral cL :=
    geometricallyIntegral_of_integral_recovered_cover cL R
  have hcL : cL ≫ Spec.map (CommRingCat.ofHom (algebraMap k L)) = A.hom ≫ c := by
    change (nmap ≫ Limits.pullback.fst φ c) ≫ φ =
      (nmap ≫ Limits.pullback.snd φ c) ≫ c
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
  let m : Limits.pullback ψ cL ⟶ Limits.pullback ψ (Limits.pullback.fst φ c) :=
    coefficientModelMap ψ (Limits.pullback.fst φ c) nmap
  let T : Limits.pullback ψ (Limits.pullback.fst φ c) ≅
      Limits.pullback (Spec.algebraMap k κ) c := constantFieldTowerIso k κ L C c
  have hmfst : m ≫ Limits.pullback.fst ψ (Limits.pullback.fst φ c) =
      Limits.pullback.fst ψ cL := Limits.pullback.lift_fst _ _ _
  have hmsnd : m ≫ Limits.pullback.snd ψ (Limits.pullback.fst φ c) =
      Limits.pullback.snd ψ cL ≫ nmap := Limits.pullback.lift_snd _ _ _
  have hTfst : T.hom ≫ Limits.pullback.fst (Spec.algebraMap k κ) c =
      Limits.pullback.fst ψ (Limits.pullback.fst φ c) :=
    constantFieldTowerIso_hom_fst k κ L C c
  have hTsnd : T.hom ≫ Limits.pullback.snd (Spec.algebraMap k κ) c =
      Limits.pullback.snd ψ (Limits.pullback.fst φ c) ≫ Limits.pullback.snd φ c :=
    constantFieldTowerIso_hom_snd k κ L C c
  have hRmap : R.hom ≫ d = m ≫ T.hom := hR
  have hRcoeff : R.hom ≫ M.toBase = Limits.pullback.fst ψ cL := by
    calc
      R.hom ≫ M.toBase = R.hom ≫ (d ≫ Limits.pullback.fst (Spec.algebraMap k κ) c) :=
        congrArg (fun f : M.C ⟶ Spec (.of κ) => R.hom ≫ f) hd.symm
      _ = (R.hom ≫ d) ≫ Limits.pullback.fst (Spec.algebraMap k κ) c :=
        (Category.assoc _ _ _).symm
      _ = (m ≫ T.hom) ≫ Limits.pullback.fst (Spec.algebraMap k κ) c :=
        congrArg (fun f => f ≫ Limits.pullback.fst (Spec.algebraMap k κ) c) hRmap
      _ = m ≫ (T.hom ≫ Limits.pullback.fst (Spec.algebraMap k κ) c) :=
        Category.assoc _ _ _
      _ = m ≫ Limits.pullback.fst ψ (Limits.pullback.fst φ c) :=
        congrArg (fun f => m ≫ f) hTfst
      _ = Limits.pullback.fst ψ cL := hmfst
  have hRbase : R.hom ≫ (d ≫ Limits.pullback.snd (Spec.algebraMap k κ) c) =
      Limits.pullback.snd ψ cL ≫ a := by
    calc
      R.hom ≫ (d ≫ Limits.pullback.snd (Spec.algebraMap k κ) c) =
          (R.hom ≫ d) ≫ Limits.pullback.snd (Spec.algebraMap k κ) c :=
        (Category.assoc _ _ _).symm
      _ = (m ≫ T.hom) ≫ Limits.pullback.snd (Spec.algebraMap k κ) c :=
        congrArg (fun f => f ≫ Limits.pullback.snd (Spec.algebraMap k κ) c) hRmap
      _ = m ≫ (T.hom ≫ Limits.pullback.snd (Spec.algebraMap k κ) c) :=
        Category.assoc _ _ _
      _ = m ≫ (Limits.pullback.snd ψ (Limits.pullback.fst φ c) ≫
          Limits.pullback.snd φ c) := congrArg (fun f => m ≫ f) hTsnd
      _ = (m ≫ Limits.pullback.snd ψ (Limits.pullback.fst φ c)) ≫
          Limits.pullback.snd φ c := (Category.assoc _ _ _).symm
      _ = (Limits.pullback.snd ψ cL ≫ nmap) ≫ Limits.pullback.snd φ c :=
        congrArg (fun f => f ≫ Limits.pullback.snd φ c) hmsnd
      _ = Limits.pullback.snd ψ cL ≫ a := Category.assoc _ _ _
  let cA : A.left ⟶ Spec (.of L) := cL
  let tA : B.left ⟶ A.left := t
  have : GeometricallyIntegral cA := hgeomL
  have hcA : cA ≫ Spec.algebraMap k L = A.hom ≫ c := hcL
  have htA : tA ≫ A.hom = B.hom := ht
  have hboundary : Nat.card (GeometricBoundaryPoint L κ cA (A.hom ⁻¹ᵁ U).ι) =
      Nat.card (M.openBoundaryPlaces
        ((d ≫ Limits.pullback.snd (Spec.algebraMap k κ) c) ⁻¹ᵁ U).ι) :=
    geometricBoundary_card_eq_of_recovered_model L κ M cA A.hom
      (d ≫ Limits.pullback.snd (Spec.algebraMap k κ) c) U R hRcoeff hRbase
  obtain ⟨hBIntegral, hE, cE, σ, hbase, hproper, hsmooth, hgeom, hgeneric, hbound⟩ :=
    exists_fullConstants_boundary_domination_of_perfectField k L κ c B A cA hcA tA htA U hU
  refine ⟨B, hB, y, hfirst, ⟨H, hH, hHfirst⟩, hBIntegral, ?_⟩
  intro integralB cB algB E
  refine ⟨hE, cE, σ, hbase, hproper, hsmooth, hgeom, hgeneric, ?_⟩
  rw [hboundary] at hbound
  exact hcount.trans hbound

/-- Over a finite base the normal dominating cover has a finite full constant field. -/
theorem exists_normal_cover_three_boundary_of_abelian_geometric_model
    (k κ : Type) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    [ConnectedSpace (show Scheme from Limits.pullback (Spec.algebraMap k κ) c)]
    (U : C.Opens) (hU : (U : Set C).Nonempty)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) c)
    {F : Type} [Field F] [Algebra κ F] (M : CurveModel κ F)
    (d : M.C ⟶ Limits.pullback (Spec.algebraMap k κ) c) [IsFiniteEtale d]
    (hd : d ≫ Limits.pullback.fst (Spec.algebraMap k κ) c = M.toBase)
    [IsGalois (AlgebraicGeometry.FiniteEtale.mk d)]
    [IsMulCommutative (Aut (AlgebraicGeometry.FiniteEtale.mk d))]
    (w : (AlgebraicGeometry.FiniteEtale.fiber xi).obj
      (AlgebraicGeometry.FiniteEtale.mk d))
    (hcount : 3 ≤ Nat.card
      (M.openBoundaryPlaces ((d ≫ Limits.pullback.snd (Spec.algebraMap k κ) c) ⁻¹ᵁ U).ι)) :
    ∃ (B : AlgebraicGeometry.FiniteEtale C) (_ : IsGalois B)
      (y : (AlgebraicGeometry.FiniteEtale.fiber
        (xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c)).obj B),
      arithmeticFirstKernel
        (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ c
          (xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c)).toMonoidHom.ker ≤
        MulAction.stabilizer π₁ᵉᵗ(xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c) y ∧
      (∃ H : OpenNormalSubgroup (ArithmeticThreeStepQuotient
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ c
            (xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c)).toMonoidHom.ker),
        H.toSubgroup.comap (arithmeticThreeStepMk
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ c
            (xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c)).toMonoidHom.ker).toMonoidHom =
            MulAction.stabilizer π₁ᵉᵗ(xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c) y ∧
        arithmeticFirstKernel (arithmeticThreeStepProjection
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ c
            (xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c))).toMonoidHom.ker ≤
          H.toSubgroup) ∧
      ∃ (hBIntegral : IsIntegral B.left),
        let : IsIntegral B.left := hBIntegral
        let cB : B.left ⟶ Spec (.of k) := B.hom ≫ c
        let : Algebra k B.left.functionField := (baseToFunctionField cB).toAlgebra
        let E := algebraicClosure k B.left.functionField
        Finite E ∧ ∃ (cE : B.left ⟶ Spec (.of E)) (σ : E →ₐ[k] κ),
          cE ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) = B.hom ≫ c ∧
          IsProper cE ∧ SmoothOfRelativeDimension 1 cE ∧ GeometricallyIntegral cE ∧
          B.left.fromSpecStalk (genericPoint B.left) ≫ cE =
            Spec.map (CommRingCat.ofHom (algebraMap E B.left.functionField)) ∧
          let : Algebra E κ := σ.toRingHom.toAlgebra
          3 ≤ Nat.card (GeometricBoundaryPoint E κ cE (B.hom ⁻¹ᵁ U).ι) := by
  obtain ⟨B, hB, y, hFirst, hThreeStep, hInt, hModel⟩ :=
    exists_normal_cover_three_boundary_of_abelian_geometric_model_of_perfectField
      k κ c U hU xi M d hd w hcount
  refine ⟨B, hB, y, hFirst, hThreeStep, hInt, ?_⟩
  intro hIntegral cB algB E
  obtain ⟨hE, h⟩ := hModel
  let : Module.Finite k E := hE
  exact ⟨Module.finite_of_finite k, h⟩


/-- The proper normal growth construction restricts to an actual Galois
cover of the original open curve. The original open arithmetic three-step
quotient contains its exact pointed subgroup, while the unchanged proper
cover is its geometrically integral compactification over full constants
and has at least three omitted geometric points. -/
theorem exists_normal_open_cover_three_boundary_of_abelian_geometric_model_of_perfectField
    (k κ : Type) [Field k] [PerfectField k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    [ConnectedSpace (show Scheme from Limits.pullback (Spec.algebraMap k κ) c)]
    (U : C.Opens) (hU : (U : Set C).Nonempty)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) c)
    (xiU : Spec (.of Ω) ⟶ U)
    (hxi : xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c = xiU ≫ U.ι)
    {F : Type} [Field F] [Algebra κ F] (M : CurveModel κ F)
    (d : M.C ⟶ Limits.pullback (Spec.algebraMap k κ) c) [IsFiniteEtale d]
    (hd : d ≫ Limits.pullback.fst (Spec.algebraMap k κ) c = M.toBase)
    [IsGalois (AlgebraicGeometry.FiniteEtale.mk d)]
    [IsMulCommutative (Aut (AlgebraicGeometry.FiniteEtale.mk d))]
    (w : (AlgebraicGeometry.FiniteEtale.fiber xi).obj
      (AlgebraicGeometry.FiniteEtale.mk d))
    (hcount : 3 ≤ Nat.card
      (M.openBoundaryPlaces ((d ≫ Limits.pullback.snd (Spec.algebraMap k κ) c) ⁻¹ᵁ U).ι)) :
    let : Nonempty U := hU.to_subtype
    let : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
    ∃ (B : AlgebraicGeometry.FiniteEtale C) (_ : IsGalois B)
      (hBIntegral : IsIntegral B.left),
      let : IsIntegral B.left := hBIntegral
      let P := (AlgebraicGeometry.FiniteEtale.pullback U.ι).obj B
      IsGalois P ∧ ∃ (yU : (AlgebraicGeometry.FiniteEtale.fiber xiU).obj P)
        (H : OpenNormalSubgroup (ArithmeticThreeStepQuotient
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ
            (U.ι ≫ c) xiU).toMonoidHom.ker)),
        H.toSubgroup.comap (arithmeticThreeStepMk
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ
            (U.ι ≫ c) xiU).toMonoidHom.ker).toMonoidHom =
              MulAction.stabilizer π₁ᵉᵗ(xiU) yU ∧
        arithmeticFirstKernel (arithmeticThreeStepProjection
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ
            (U.ι ≫ c) xiU)).toMonoidHom.ker ≤ H.toSubgroup ∧
        let cB : B.left ⟶ Spec (.of k) := B.hom ≫ c
        let : Algebra k B.left.functionField := (baseToFunctionField cB).toAlgebra
        let E := algebraicClosure k B.left.functionField
        Module.Finite k E ∧ ∃ (cE : B.left ⟶ Spec (.of E)) (σ : E →ₐ[k] κ),
          cE ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) = B.hom ≫ c ∧
          IsProper cE ∧ SmoothOfRelativeDimension 1 cE ∧ GeometricallyIntegral cE ∧
          B.left.fromSpecStalk (genericPoint B.left) ≫ cE =
            Spec.map (CommRingCat.ofHom (algebraMap E B.left.functionField)) ∧
          SmoothOfRelativeDimension 1 (Limits.pullback.fst B.hom U.ι ≫ cE) ∧
          GeometricallyIntegral (Limits.pullback.fst B.hom U.ι ≫ cE) ∧
          let : Algebra E κ := σ.toRingHom.toAlgebra
          3 ≤ Nat.card (GeometricBoundaryPoint E κ cE
            (Limits.pullback.fst B.hom U.ι)) := by
  intro hUNonempty hUIntegral
  have : IsDominant U.ι := ⟨U.ι.denseRange_of_isOpenImmersion⟩
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsIntegrallyClosed Γ(Spec (.of k), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral C := IsNormalIntegral.of_stalks C
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk c x).2)
  have hcover := exists_normal_cover_three_boundary_of_abelian_geometric_model_of_perfectField
    k κ c U hU xi M d hd w hcount
  rw [hxi] at hcover
  obtain ⟨B, hB, y, hfirst, _, hBIntegral, hE, cE, σ,
    hbase, hproper, hsmooth, hgeom, hgeneric, hboundary⟩ := hcover
  have : IsGalois B := hB
  refine ⟨B, hB, hBIntegral, ?_⟩
  intro integralB P
  have : IsProper cE := hproper
  have : SmoothOfRelativeDimension 1 cE := hsmooth
  have : GeometricallyIntegral cE := hgeom
  obtain ⟨hP, yU, _, H, hH, hHfirst⟩ :=
    AlgebraicGeometry.FiniteEtale.exists_threeStep_image_of_firstKernel_cover_restriction
      k κ U.ι c xiU B y hfirst
  have : IsGalois P := hP
  have : ConnectedSpace P.left :=
    AlgebraicGeometry.FiniteEtale.connectedSpace_left_of_isConnected P
  have : Nonempty (Limits.pullback B.hom U.ι : Scheme) :=
    inferInstanceAs (Nonempty P.left)
  have : Surjective (Limits.pullback.fst B.hom U.ι ≫ cE) :=
    ⟨Function.surjective_to_subsingleton _⟩
  have hopenSmooth : SmoothOfRelativeDimension 1 (Limits.pullback.fst B.hom U.ι ≫ cE) :=
    smoothOfRelativeDimension_comp 0 1 (Limits.pullback.fst B.hom U.ι) cE
  have hopenGeom : GeometricallyIntegral (Limits.pullback.fst B.hom U.ι ≫ cE) :=
    GeometricallyIntegral.comp_of_isOpenImmersion (Limits.pullback.fst B.hom U.ι) cE
  refine ⟨hP, yU, H, hH, hHfirst, ?_⟩
  intro cB algB E
  refine ⟨hE, cE, σ, hbase, hproper, hsmooth, hgeom, hgeneric,
    hopenSmooth, hopenGeom, ?_⟩
  simpa only [GeometricBoundaryPoint, Scheme.Pullback.range_fst,
    Scheme.Opens.range_ι, Scheme.Hom.coe_preimage] using hboundary

/-- The open normal cover over a finite base retains its finite full constant field. -/
theorem exists_normal_open_cover_three_boundary_of_abelian_geometric_model
    (k κ : Type) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    [ConnectedSpace (show Scheme from Limits.pullback (Spec.algebraMap k κ) c)]
    (U : C.Opens) (hU : (U : Set C).Nonempty)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) c)
    (xiU : Spec (.of Ω) ⟶ U)
    (hxi : xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c = xiU ≫ U.ι)
    {F : Type} [Field F] [Algebra κ F] (M : CurveModel κ F)
    (d : M.C ⟶ Limits.pullback (Spec.algebraMap k κ) c) [IsFiniteEtale d]
    (hd : d ≫ Limits.pullback.fst (Spec.algebraMap k κ) c = M.toBase)
    [IsGalois (AlgebraicGeometry.FiniteEtale.mk d)]
    [IsMulCommutative (Aut (AlgebraicGeometry.FiniteEtale.mk d))]
    (w : (AlgebraicGeometry.FiniteEtale.fiber xi).obj
      (AlgebraicGeometry.FiniteEtale.mk d))
    (hcount : 3 ≤ Nat.card
      (M.openBoundaryPlaces ((d ≫ Limits.pullback.snd (Spec.algebraMap k κ) c) ⁻¹ᵁ U).ι)) :
    let : Nonempty U := hU.to_subtype
    let : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
    ∃ (B : AlgebraicGeometry.FiniteEtale C) (_ : IsGalois B)
      (hBIntegral : IsIntegral B.left),
      let : IsIntegral B.left := hBIntegral
      let P := (AlgebraicGeometry.FiniteEtale.pullback U.ι).obj B
      IsGalois P ∧ ∃ (yU : (AlgebraicGeometry.FiniteEtale.fiber xiU).obj P)
        (H : OpenNormalSubgroup (ArithmeticThreeStepQuotient
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ
            (U.ι ≫ c) xiU).toMonoidHom.ker)),
        H.toSubgroup.comap (arithmeticThreeStepMk
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ
            (U.ι ≫ c) xiU).toMonoidHom.ker).toMonoidHom =
              MulAction.stabilizer π₁ᵉᵗ(xiU) yU ∧
        arithmeticFirstKernel (arithmeticThreeStepProjection
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ
            (U.ι ≫ c) xiU)).toMonoidHom.ker ≤ H.toSubgroup ∧
        let cB : B.left ⟶ Spec (.of k) := B.hom ≫ c
        let : Algebra k B.left.functionField := (baseToFunctionField cB).toAlgebra
        let E := algebraicClosure k B.left.functionField
        Finite E ∧ ∃ (cE : B.left ⟶ Spec (.of E)) (σ : E →ₐ[k] κ),
          cE ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) = B.hom ≫ c ∧
          IsProper cE ∧ SmoothOfRelativeDimension 1 cE ∧ GeometricallyIntegral cE ∧
          B.left.fromSpecStalk (genericPoint B.left) ≫ cE =
            Spec.map (CommRingCat.ofHom (algebraMap E B.left.functionField)) ∧
          SmoothOfRelativeDimension 1 (Limits.pullback.fst B.hom U.ι ≫ cE) ∧
          GeometricallyIntegral (Limits.pullback.fst B.hom U.ι ≫ cE) ∧
          let : Algebra E κ := σ.toRingHom.toAlgebra
          3 ≤ Nat.card (GeometricBoundaryPoint E κ cE
            (Limits.pullback.fst B.hom U.ι)) := by
  intro hUNonempty hUIntegral
  obtain ⟨B, hB, hInt, hOpen⟩ :=
    exists_normal_open_cover_three_boundary_of_abelian_geometric_model_of_perfectField
      k κ c U hU xi xiU hxi M d hd w hcount
  refine ⟨B, hB, hInt, ?_⟩
  intro hIntegral P
  obtain ⟨hP, y, H, hH, hFirst, hModel⟩ := hOpen
  refine ⟨hP, y, H, hH, hFirst, ?_⟩
  intro cB algB E
  obtain ⟨hE, h⟩ := hModel
  let : Module.Finite k E := hE
  exact ⟨Module.finite_of_finite k, h⟩


/-- For the small-boundary affine hyperbolic cases, the geometric growth
cover is itself constructed by an invertible prime-degree proper cover.
Finite descent and normal domination then give an actual original-open
three-step cover with at least three boundary points over its full constants.
No geometric growth cover is part of the hypotheses. -/
theorem exists_normal_open_cover_three_boundary_of_small_boundary_of_perfectField
    (k κ : Type) [Field k] [PerfectField k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (U : C.Opens) (hU : (U : Set C).Nonempty)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) c)
    (xiU : Spec (.of Ω) ⟶ U)
    (hxi : xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c = xiU ≫ U.ι) :
    let Cκ := Limits.pullback (Spec.algebraMap k κ) c
    let cκ := Limits.pullback.fst (Spec.algebraMap k κ) c
    let _ : IsIntegral Cκ :=
      GeometricallyIntegral.geometrically_isIntegral (f := c) (Spec.algebraMap k κ)
        (Limits.pullback.snd (Spec.algebraMap k κ) c) cκ
        (CategoryTheory.IsPullback.of_hasPullback (Spec.algebraMap k κ) c).flip
    let _ : Algebra κ Cκ.functionField := (baseToFunctionField cκ).toAlgebra
    let Mκ := CurveModel.ofSmoothProperCurve cκ
    let V := Limits.pullback.snd (Spec.algebraMap k κ) c ⁻¹ᵁ U
    (Mκ.openBoundaryPlaces V.ι).Nonempty →
      Nat.card (Mκ.openBoundaryPlaces V.ι) ≤ 2 →
      0 < 2 * (genusFF κ Cκ.functionField : ℤ) - 2 +
        (Nat.card (Mκ.openBoundaryPlaces V.ι) : ℤ) →
    let : Nonempty U := hU.to_subtype
    let : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
    ∃ (B : AlgebraicGeometry.FiniteEtale C) (_ : IsGalois B)
      (hBIntegral : IsIntegral B.left),
      let : IsIntegral B.left := hBIntegral
      let P := (AlgebraicGeometry.FiniteEtale.pullback U.ι).obj B
      IsGalois P ∧ ∃ (yU : (AlgebraicGeometry.FiniteEtale.fiber xiU).obj P)
        (H : OpenNormalSubgroup (ArithmeticThreeStepQuotient
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ
            (U.ι ≫ c) xiU).toMonoidHom.ker)),
        H.toSubgroup.comap (arithmeticThreeStepMk
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ
            (U.ι ≫ c) xiU).toMonoidHom.ker).toMonoidHom =
              MulAction.stabilizer π₁ᵉᵗ(xiU) yU ∧
        arithmeticFirstKernel (arithmeticThreeStepProjection
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ
            (U.ι ≫ c) xiU)).toMonoidHom.ker ≤ H.toSubgroup ∧
        let cB : B.left ⟶ Spec (.of k) := B.hom ≫ c
        let : Algebra k B.left.functionField := (baseToFunctionField cB).toAlgebra
        let E := algebraicClosure k B.left.functionField
        Module.Finite k E ∧ ∃ (cE : B.left ⟶ Spec (.of E)) (σ : E →ₐ[k] κ),
          cE ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) = B.hom ≫ c ∧
          IsProper cE ∧ SmoothOfRelativeDimension 1 cE ∧ GeometricallyIntegral cE ∧
          B.left.fromSpecStalk (genericPoint B.left) ≫ cE =
            Spec.map (CommRingCat.ofHom (algebraMap E B.left.functionField)) ∧
          SmoothOfRelativeDimension 1 (Limits.pullback.fst B.hom U.ι ≫ cE) ∧
          GeometricallyIntegral (Limits.pullback.fst B.hom U.ι ≫ cE) ∧
          let : Algebra E κ := σ.toRingHom.toAlgebra
          3 ≤ Nat.card (GeometricBoundaryPoint E κ cE
            (Limits.pullback.fst B.hom U.ι)) := by
  intro Cκ cκ hIntegral alg Mκ V hboundary hsmall hhyperbolic hUNonempty hUIntegral
  have hV : (V : Set Cκ).Nonempty := by
    obtain ⟨x, hx⟩ := hU
    obtain ⟨z, hz⟩ := (Limits.pullback.snd (Spec.algebraMap k κ) c).surjective x
    refine ⟨z, ?_⟩
    change Limits.pullback.snd (Spec.algebraMap k κ) c z ∈ U
    rw [hz]
    exact hx
  obtain ⟨F, hF, aF, M, d, hd, het, hGalois, hab, _, hcount, _⟩ :=
    GeometricFundamentalGroup.exists_abelian_cover_three_boundary_of_small_boundary
      Mκ V hV hboundary hsmall hhyperbolic
  let dC : M.C ⟶ Limits.pullback (Spec.algebraMap k κ) c := d
  have : IsFiniteEtale dC := het
  have hdC : dC ≫ Limits.pullback.fst (Spec.algebraMap k κ) c = M.toBase := hd
  have : IsGalois (AlgebraicGeometry.FiniteEtale.mk dC) := hGalois
  have : IsMulCommutative (Aut (AlgebraicGeometry.FiniteEtale.mk dC)) := hab
  obtain ⟨w⟩ := nonempty_fiber_of_isConnected
    (AlgebraicGeometry.FiniteEtale.fiber xi) (AlgebraicGeometry.FiniteEtale.mk dC)
  change 3 ≤ Nat.card
    (M.openBoundaryPlaces ((dC ≫ Limits.pullback.snd (Spec.algebraMap k κ) c) ⁻¹ᵁ U).ι)
    at hcount
  exact exists_normal_open_cover_three_boundary_of_abelian_geometric_model_of_perfectField
    k κ c U hU xi xiU hxi M dC hdC w hcount

/-- The original open growth cover has a finite full constant field over a finite base. -/
theorem exists_normal_open_cover_three_boundary_of_small_boundary
    (k κ : Type) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (U : C.Opens) (hU : (U : Set C).Nonempty)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) c)
    (xiU : Spec (.of Ω) ⟶ U)
    (hxi : xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) c = xiU ≫ U.ι) :
    let Cκ := Limits.pullback (Spec.algebraMap k κ) c
    let cκ := Limits.pullback.fst (Spec.algebraMap k κ) c
    let _ : IsIntegral Cκ :=
      GeometricallyIntegral.geometrically_isIntegral (f := c) (Spec.algebraMap k κ)
        (Limits.pullback.snd (Spec.algebraMap k κ) c) cκ
        (CategoryTheory.IsPullback.of_hasPullback (Spec.algebraMap k κ) c).flip
    let _ : Algebra κ Cκ.functionField := (baseToFunctionField cκ).toAlgebra
    let Mκ := CurveModel.ofSmoothProperCurve cκ
    let V := Limits.pullback.snd (Spec.algebraMap k κ) c ⁻¹ᵁ U
    (Mκ.openBoundaryPlaces V.ι).Nonempty →
      Nat.card (Mκ.openBoundaryPlaces V.ι) ≤ 2 →
      0 < 2 * (genusFF κ Cκ.functionField : ℤ) - 2 +
        (Nat.card (Mκ.openBoundaryPlaces V.ι) : ℤ) →
    let : Nonempty U := hU.to_subtype
    let : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
    ∃ (B : AlgebraicGeometry.FiniteEtale C) (_ : IsGalois B)
      (hBIntegral : IsIntegral B.left),
      let : IsIntegral B.left := hBIntegral
      let P := (AlgebraicGeometry.FiniteEtale.pullback U.ι).obj B
      IsGalois P ∧ ∃ (yU : (AlgebraicGeometry.FiniteEtale.fiber xiU).obj P)
        (H : OpenNormalSubgroup (ArithmeticThreeStepQuotient
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ
            (U.ι ≫ c) xiU).toMonoidHom.ker)),
        H.toSubgroup.comap (arithmeticThreeStepMk
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ
            (U.ι ≫ c) xiU).toMonoidHom.ker).toMonoidHom =
              MulAction.stabilizer π₁ᵉᵗ(xiU) yU ∧
        arithmeticFirstKernel (arithmeticThreeStepProjection
          (AlgebraicGeometry.FiniteEtale.arithmeticFundamentalGroupHom k κ
            (U.ι ≫ c) xiU)).toMonoidHom.ker ≤ H.toSubgroup ∧
        let cB : B.left ⟶ Spec (.of k) := B.hom ≫ c
        let : Algebra k B.left.functionField := (baseToFunctionField cB).toAlgebra
        let E := algebraicClosure k B.left.functionField
        Finite E ∧ ∃ (cE : B.left ⟶ Spec (.of E)) (σ : E →ₐ[k] κ),
          cE ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) = B.hom ≫ c ∧
          IsProper cE ∧ SmoothOfRelativeDimension 1 cE ∧ GeometricallyIntegral cE ∧
          B.left.fromSpecStalk (genericPoint B.left) ≫ cE =
            Spec.map (CommRingCat.ofHom (algebraMap E B.left.functionField)) ∧
          SmoothOfRelativeDimension 1 (Limits.pullback.fst B.hom U.ι ≫ cE) ∧
          GeometricallyIntegral (Limits.pullback.fst B.hom U.ι ≫ cE) ∧
          let : Algebra E κ := σ.toRingHom.toAlgebra
          3 ≤ Nat.card (GeometricBoundaryPoint E κ cE
            (Limits.pullback.fst B.hom U.ι)) := by
  intro Cκ cκ hIntegral alg Mκ V hboundary hsmall hhyper hUNonempty hUIntegral
  obtain ⟨B, hB, hInt, hOpen⟩ :=
    exists_normal_open_cover_three_boundary_of_small_boundary_of_perfectField
      k κ c U hU xi xiU hxi hboundary hsmall hhyper
  refine ⟨B, hB, hInt, ?_⟩
  intro hIntegralB P
  obtain ⟨hP, y, H, hH, hFirst, hModel⟩ := hOpen
  refine ⟨hP, y, H, hH, hFirst, ?_⟩
  intro cB algB E
  obtain ⟨hE, h⟩ := hModel
  let : Module.Finite k E := hE
  exact ⟨Module.finite_of_finite k, h⟩


end AnabelianGeometry.FiniteField
