module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalFrobeniusData
public import Nyll.AnabelianGeometry.WeightFiltration.TorsionTateSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.FinitelyGeneratedNormalGoodModel
public import Nyll.AnabelianGeometry.WeightFiltration.GeometricPrimaryFunctoriality
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.GeometricPrimaryConstantRestriction
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.AlgebraicPointsPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Existence
public import Nyll.AlgebraicCurves.Geometry.Schemes.Points.FiniteIntermediateFieldSection
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeBaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedExtensions
public import Nyll.GaloisCohomology.Kummer.Concrete.FixedSubgroupTopology
public import Nyll.JacobianVarieties.Kummer.ArithmeticTateComparison
public import Nyll.ProCGroups.FiniteGroups.PrimeSigma
public import Nyll.SchemeTheory.FunctionFields.GenericPointNaturality
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.Separable

/-! # Positive powers of an actual good reduction Frobenius have no Tate fixed vectors -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open ProCGroups GoodReductionJacobian NeronModelInfra
open GoodReductionJacobian.RelativeGroupLaw (baseChangeStr)
open EtaleFundamentalGroups.StrictHenselian

namespace AnabelianGeometry.WeightFiltration

/-- One arithmetic Frobenius has the residue-cardinality action on roots,
and no positive power has nontrivial fixed vectors on the restricted Tate
module of the original proper smooth group. -/
theorem exists_normalLocal_frobenius_no_periodic_tate_vectors
    (H K L : Type)
    [CommRing H] [IsDomain H] [IsIntegrallyClosed H] [IsLocalRing H]
    [Finite (ResidueField H)]
    [Field K] [Field L] [Algebra H K] [IsFractionRing H K]
    [Algebra K L] [Algebra H L] [IsScalarTower H K L] [IsGalois K L] [IsSepClosed L]
    {A : Scheme} {f : A ⟶ Spec (.of H)} [IsProper f] [Smooth f] [CompactSpace A]
    (G : GoodReductionJacobian.RelativeGroupLaw H f) (hc : G.IsCommutative)
    (I : Submonoid ℕ+) (hI : ∀ n : I, IsUnit ((n.val : ℕ) : H)) :
    let q := Nat.card (ResidueField H)
    ∃ σ : Gal(L/K),
      1 < q ∧
      (∀ (n : I) (z : L), z ^ (n.val : ℕ) = 1 → σ z = z ^ q) ∧
      ∀ (m : ℕ), 0 < m → ∀ x : Multiplicative (RestrictedTateModule (G.AlgPoints hc L) I),
        G.restrictedTateCoefficientMap hc ((σ ^ m).restrictScalars H).toAlgHom I x = x →
          x = 1 := by
  intro q
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal (integralClosure H L)
  let : Q.IsMaximal := hQ
  let R := Localization.AtPrime Q
  let : Algebra R L := (integralClosurePrimeToAmbientField H K L Q).toAlgebra
  obtain ⟨hRh, hRn, hRf, hRt, σ, τ, hcompat, hres, _, hroot⟩ :=
    exists_normalization_frobenius_data H K L Q
  let : HenselianLocalRing R := hRh
  let : IsIntegrallyClosed R := hRn
  let : IsFractionRing R L := hRf
  let : IsScalarTower H R L := hRt
  have hq : 1 < q := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  refine ⟨σ, hq, fun n z hz => hroot (n.val : ℕ) (hI n) z hz, ?_⟩
  intro m hm x hx
  have hpow (n : ℕ) (r : R) :
      (σ ^ n) (algebraMap R L r) = algebraMap R L ((τ ^ n) r) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' σ n, AlgEquiv.mul_apply, ih, hcompat, pow_succ' τ n, AlgEquiv.mul_apply]
  have hresPow (n : ℕ) (r : R) : residue R ((τ ^ n) r) = (residue R r) ^ (q ^ n) := by
    induction n generalizing r with
    | zero => simp only [pow_zero, AlgEquiv.one_apply, pow_one]
    | succ n ih =>
      rw [pow_succ' τ n, AlgEquiv.mul_apply,
        ← SchemeTheory.residueAlgEquiv_residue H R τ ((τ ^ n) r), hres, ih]
      change ((residue R r) ^ (q ^ n)) ^ q = (residue R r) ^ (q ^ (n + 1))
      rw [← pow_mul, pow_succ q n]
  have hresApply (z : ResidueField R) : SchemeTheory.residueAlgEquiv H R (τ ^ m) z =
      z ^ (q ^ m) := by
    obtain ⟨r, rfl⟩ := residue_surjective z
    exact (SchemeTheory.residueAlgEquiv_residue H R (τ ^ m) r).trans (hresPow m r)
  have hpowlarge : 1 < q ^ m := one_lt_pow₀ hq hm.ne'
  let P : Polynomial (ResidueField R) := Polynomial.X ^ (q ^ m) - Polynomial.X
  have hP : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hpowlarge
  have hfin : Set.Finite
      {z : ResidueField R | SchemeTheory.residueAlgEquiv H R (τ ^ m) z = z} := by
    apply (Polynomial.finite_setOfPred_isRoot hP).subset
    intro z hz
    change SchemeTheory.residueAlgEquiv H R (τ ^ m) z = z at hz
    rw [hresApply] at hz
    simpa only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero, Set.mem_ofPred_eq] using hz
  let : Finite {z : ResidueField R // SchemeTheory.residueAlgEquiv H R (τ ^ m) z = z} :=
    hfin.to_subtype
  exact G.restrictedTate_eq_one_of_specialization_fixed_values hc R L I hI (τ ^ m)
    ((σ ^ m).restrictScalars H) (hpow m) x hx

/-- A single arithmetic Frobenius for a good model in characteristic zero
acts by a residue-cardinality power on every primary root. No positive
power fixes a nontrivial vector on the original primary Tate module. -/
theorem exists_finitelyGenerated_frobenius_no_periodic_tate_vectors
    (k K : Type) [Field k] [CharZero k] [Field.FG k]
    [Field K] [Algebra k K] [IsAlgClosure k K]
    {X : Scheme} {f : X ⟶ Spec (.of k)}
    (G : GoodReductionJacobian.RelativeGroupLaw k f) (hc : G.IsCommutative)
    (hX : AbelianSchemePropertyBundle k f) (p : ℕ) [Fact p.Prime] :
    let I := sigmaTorsionIndices ({p} : Set ℕ)
    ∃ (σ : Gal(K/k)) (q : ℕ),
      1 < q ∧
      (∀ (n : I) (z : K), z ^ (n.val : ℕ) = 1 → σ z = z ^ q) ∧
      ∀ (m : ℕ), 0 < m → ∀ x : Multiplicative (RestrictedTateModule (G.AlgPoints hc K) I),
        G.restrictedTateCoefficientMap hc (σ ^ m).toAlgHom I x = x → x = 1 := by
  intro I
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  obtain ⟨T, _, _, hfrac, m, hm, hmodel⟩ :=
    G.exists_finitelyGenerated_normal_local_good_model k inferInstance hc hX p
      (Fact.out : p.Prime).ne_zero
  let : IsFractionRing T k := hfrac
  let : m.IsMaximal := hm
  let H := Localization.AtPrime m
  let : Algebra H k :=
    EtaleFundamentalGroups.localizationAtPrimeToFractionFieldAlgebra (K := k) m
  obtain ⟨hdom, hlocal, _, hnormal, hfracH, hfinite, _, _, hnotdvd,
      A, f₀, G₀, a, ha, hA, hc₀, hmul⟩ := hmodel
  let : IsDomain H := hdom
  let : IsLocalRing H := hlocal
  let : IsIntegrallyClosed H := hnormal
  let : IsFractionRing H k := hfracH
  let : Finite (ResidueField H) := hfinite
  let : Algebra H K := ((algebraMap k K).comp (algebraMap H k)).toAlgebra
  let : IsScalarTower H k K := IsScalarTower.of_algebraMap_eq' rfl
  let : Smooth f₀ := hA.smooth
  let : IsProper f₀ := hA.proper
  let : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace f₀
  have hI (n : I) : IsUnit ((n.val : ℕ) : H) :=
    sigmaTorsionIndices.isUnit_natCast (ringChar (ResidueField H)) ({p} : Set ℕ)
      (fun h => hnotdvd (by rw [Set.mem_singleton_iff.mp h])) n
  obtain ⟨σ, hq, hroot, htate⟩ :=
    exists_normalLocal_frobenius_no_periodic_tate_vectors H k K G₀ hc₀ I hI
  refine ⟨σ, Nat.card (ResidueField H), hq, hroot, ?_⟩
  intro n hn x hx
  let B := G₀.algPointsPullbackEquiv hc₀ G hc a ha hmul K
  let tB := RestrictedTateModule.mapEquiv (S := I) B
  have hB : tB (G.restrictedTateCoefficientMap hc (σ ^ n).toAlgHom I x) =
      G₀.restrictedTateCoefficientMap hc₀ ((σ ^ n).restrictScalars H).toAlgHom I (tB x) := by
    apply Multiplicative.toAdd.injective
    apply RestrictedTateModule.ext
    intro j
    exact G₀.algPointsPullbackEquiv_equivariant hc₀ G hc a ha hmul K (σ ^ n)
      (RestrictedTateModule.evaluation (G.AlgPoints hc K) I j (Multiplicative.toAdd x))
  apply tB.injective
  rw [map_one]
  exact htate n hn (tB x) (hB.symm.trans (congrArg tB hx))

/-- The Frobenius for a good model can be chosen inside any open subgroup
of the original absolute Galois group, with the same root and Tate conclusions. -/
theorem exists_frobenius_no_periodic_tate_vectors_in_open
    (k K : Type) [Field k] [CharZero k] [Field.FG k]
    [Field K] [Algebra k K] [IsAlgClosure k K]
    {X : Scheme} {f : X ⟶ Spec (.of k)}
    (G : GoodReductionJacobian.RelativeGroupLaw k f) (hc : G.IsCommutative)
    (hX : AbelianSchemePropertyBundle k f) (p : ℕ) [Fact p.Prime]
    (U : OpenSubgroup Gal(K/k)) :
    let I := sigmaTorsionIndices ({p} : Set ℕ)
    ∃ (σ : Gal(K/k)) (q : ℕ),
      σ ∈ U ∧ 1 < q ∧
      (∀ (n : I) (z : K), z ^ (n.val : ℕ) = 1 → σ z = z ^ q) ∧
      ∀ (m : ℕ), 0 < m → ∀ x : Multiplicative (RestrictedTateModule (G.AlgPoints hc K) I),
        G.restrictedTateCoefficientMap hc (σ ^ m).toAlgHom I x = x → x = 1 := by
  intro I
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  obtain ⟨L, hL, hU⟩ := (krullTopology_mem_nhds_one_iff k K (U : Set Gal(K/k))).mp
    (U.isOpen.mem_nhds U.one_mem)
  let : FiniteDimensional k L := hL
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let : Field.FG L := FieldTheory.fg_of_finiteDimensional k L inferInstance
  let : Algebra.IsAlgebraic L K := Algebra.IsAlgebraic.tower_top (K := k) L
  let : IsAlgClosure L K := ⟨inferInstance, inferInstance⟩
  let ι : Spec (.of L) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let H := G.baseChange ι
  let hH : H.IsCommutative := hc.baseChange ι
  have hHL : AbelianSchemePropertyBundle L (baseChangeStr ι f) := hX.baseChange_of_field ι
  obtain ⟨σ, q, hq, hroots, htate⟩ :=
    exists_finitelyGenerated_frobenius_no_periodic_tate_vectors L K H hH hHL p
  refine ⟨σ.restrictScalars k, q, hU (L.fixingSubgroupEquiv.symm σ).property, hq, hroots, ?_⟩
  intro n hn x hx
  let π := pullback.fst f ι
  have hπ : IsPullback π (baseChangeStr ι f) f ι := IsPullback.of_hasPullback f ι
  have hmul (Y : Scheme) (t : Y ⟶ Spec (.of L)) (z w : SchemeHomOver t (baseChangeStr ι f)) :
      (H.mul t z w).val ≫ π = (G.mul (t ≫ ι)
        ⟨z.val ≫ π, by rw [Category.assoc, hπ.w, ← Category.assoc, z.property]⟩
        ⟨w.val ≫ π, by rw [Category.assoc, hπ.w, ← Category.assoc, w.property]⟩).val :=
    congrArg Subtype.val (G.baseChangePointToBase_mul ι t z w)
  let e := G.algPointsPullbackEquiv hc H hH π hπ hmul K
  let eT := RestrictedTateModule.mapEquiv (S := I) e
  have hp : (σ ^ n).restrictScalars k = (σ.restrictScalars k) ^ n :=
    ((AlgEquiv.restrictScalarsHom k : Gal(K/L) →* Gal(K/k)).map_pow σ n)
  have he (y : Multiplicative (RestrictedTateModule (H.AlgPoints hH K) I)) :
      eT (H.restrictedTateCoefficientMap hH (σ ^ n).toAlgHom I y) =
        G.restrictedTateCoefficientMap hc ((σ ^ n).restrictScalars k).toAlgHom I (eT y) := by
    apply Multiplicative.toAdd.injective
    apply RestrictedTateModule.ext
    intro j
    exact G.algPointsPullbackEquiv_equivariant hc H hH π hπ hmul K (σ ^ n)
      (RestrictedTateModule.evaluation (H.AlgPoints hH K) I j
        (Multiplicative.toAdd y))
  have hf : H.restrictedTateCoefficientMap hH (σ ^ n).toAlgHom I (eT.symm x) = eT.symm x := by
    apply eT.injective
    rw [he, hp, eT.apply_symm_apply]
    exact hx
  exact eT.symm.injective ((htate n hn (eT.symm x) hf).trans eT.symm.map_one.symm)

section ProperCurve

open AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.RelPicard
open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian ProCGroups.ProC

/-- The Frobenius chosen in the open subgroup has no periodic nontrivial
classes on the original proper geometric primary abelianization. -/
theorem exists_proper_frobenius_no_periodic_primary_classes_in_open
    (k K : Type) [Field k] [CharZero k] [Field.FG k]
    [Field K] [Algebra k K] [IsAlgClosure k K] [IsSepClosure k K]
    {C : Scheme} (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (.of k))) c)
    (D : RelativePic0Designation k c)
    (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase] [GeometricallyConnected D.toBase]
    (p : ℕ) [Fact p.Prime] (U : OpenSubgroup Gal(K/k)) :
    let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
    let : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated c
    let Y := pullback c (specMap k K)
    let : IsIntegral Y := isIntegral_pullback_Spec_field (specMap k K)
    let s := pullbackSymmetry c (specMap k K)
    let : IsIntegral (pullback (specMap k K) c) := IsIntegral.of_isIso s.hom
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra Y.functionField Ω]
      [IsAlgClosure Y.functionField Ω],
    let xi := Y.genericExtensionMorphism Ω ≫ s.hom
    let I := sigmaTorsionIndices ({p} : Set ℕ)
    ∃ (σ : Gal(K/k)) (q : ℕ), σ ∈ U ∧ 1 < q ∧
      (∀ (n : I) (z : K), z ^ (n.val : ℕ) = 1 → σ z = z ^ q) ∧
      ∀ (m : ℕ), 0 < m → ∀ x,
        geometricSigmaAbelianGaloisAction k K C c xi ({p} : Set ℕ) (σ ^ m) x = x → x = 1 := by
  intro hcompact hqs Y hY s hYL Ω hΩ hΩclosed hFΩ hclosure xi I
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let G := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) hD
  let hc : G.IsCommutative :=
    RepresentsRelSubPic.relativeGroupLaw_isCommutative (P := algEquivZeroGroupCut c ε) hD
  have hX : AbelianSchemePropertyBundle k D.toBase :=
    { smooth := inferInstance
      proper := inferInstance
      connectedFibres := fun s => D.toBase.isConnected_preimage_singleton s
      hasGroupLaw := ⟨G⟩ }
  obtain ⟨σ, q, hσ, hq, hroot, hfixed⟩ :=
    exists_frobenius_no_periodic_tate_vectors_in_open k K G hc hX p U
  have hI (n : I) : IsUnit ((n.val : ℕ) : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.val.ne_zero)
  obtain ⟨e, he⟩ := JacobianVarieties.Kummer.exists_arithmetic_abelJacobi_sigmaTate_equiv
    (k := k) (K := K) c ε D hD ({p} : Set ℕ) hI Ω
  refine ⟨σ, q, hσ, hq, hroot, ?_⟩
  intro n hn x hx
  apply e.injective
  exact (hfixed n hn (e x) ((he (σ ^ n) x).symm.trans (congrArg e hx))).trans (e.map_one.symm)

/-- The Frobenius comparison uses the image of the open curve's supplied
geometric generic point in the original proper compactification. -/
theorem exists_proper_frobenius_no_periodic_primary_classes_at_open_generic
    (k K : Type) [Field k] [CharZero k] [Field.FG k]
    [Field K] [Algebra k K] [IsAlgClosure k K] [IsSepClosure k K]
    {C : Scheme} (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (.of k))) c)
    (D : RelativePic0Designation k c)
    (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase] [GeometricallyConnected D.toBase]
    (p : ℕ) [Fact p.Prime] (U : OpenSubgroup Gal(K/k)) :
    let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
    let : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated c
    let Y := pullback c (specMap k K)
    let : IsIntegral Y := isIntegral_pullback_Spec_field (specMap k K)
    let s := pullbackSymmetry c (specMap k K)
    let : IsIntegral (pullback (specMap k K) c) := IsIntegral.of_isIso s.hom
    ∀ (X : Scheme) [IsIntegral X] (j : X ⟶ pullback (specMap k K) c) [_hOpen : IsOpenImmersion j]
      (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra X.functionField Ω]
      [IsSepClosure X.functionField Ω],
    let xi := X.genericExtensionMorphism Ω ≫ j
    let I := sigmaTorsionIndices ({p} : Set ℕ)
    ∃ (σ : Gal(K/k)) (q : ℕ), σ ∈ U ∧ 1 < q ∧
      (∀ (n : I) (z : K), z ^ (n.val : ℕ) = 1 → σ z = z ^ q) ∧
      ∀ (m : ℕ), 0 < m → ∀ x,
        geometricPrimaryGaloisAut k K c xi p (σ ^ m) x = x → x = 1 := by
  intro hcompact hqs Y hY s hYL X hX j hj Ω hΩ hΩclosed hFΩ hsep xi I
  let v := j ≫ s.inv
  let e := v.functionFieldRingEquivOfIsOpenImmersion
  let : Algebra Y.functionField Ω :=
    ((algebraMap X.functionField Ω).comp e.toRingHom).toAlgebra
  let : Algebra.IsSeparable Y.functionField Ω :=
    Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl Ω) (by
      ext z
      change algebraMap X.functionField Ω (e (e.symm z)) = algebraMap X.functionField Ω z
      rw [e.apply_symm_apply])
  let : IsAlgClosure Y.functionField Ω := ⟨inferInstance, inferInstance⟩
  have hη : Spec.map (CommRingCat.ofHom (algebraMap Y.functionField Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
        Spec.map (CommRingCat.ofHom e.toRingHom) := Spec.map_comp _ _
  have hq : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ v :=
    EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk v v.denseRange_of_isOpenImmersion
  have hpoint : Y.genericExtensionMorphism Ω ≫ s.hom = xi := by
    dsimp only [Scheme.genericExtensionMorphism, xi]
    rw [hη, Category.assoc _ (Spec.map (CommRingCat.ofHom e.toRingHom)), hq]
    simp only [v, Category.assoc, s.inv_hom_id, Category.comp_id]
  have hσ := exists_proper_frobenius_no_periodic_primary_classes_in_open k K c ε D hD p U Ω
  change ∃ (σ : Gal(K/k)) (q : ℕ), σ ∈ U ∧ 1 < q ∧
      (∀ (n : I) (z : K), z ^ (n.val : ℕ) = 1 → σ z = z ^ q) ∧
      ∀ (m : ℕ), 0 < m → ∀ x,
        geometricSigmaAbelianGaloisAction k K C c
          (Y.genericExtensionMorphism Ω ≫ s.hom) ({p} : Set ℕ) (σ ^ m) x = x → x = 1 at hσ
  rw [hpoint] at hσ
  obtain ⟨σ, q, hU, hq, hroots, hfixed⟩ := hσ
  refine ⟨σ, q, hU, hq, hroots, ?_⟩
  intro m hm
  let A := TopologicalAbelianization (Aut (fiber xi))
  let g := geometricAbelianGaloisContinuousAut k K C c xi (σ ^ m)
  have hclass (T : FiniteGroupClass) (hT : T = FiniteGroupClass.sigmaGroup {p})
      (hhereditary : FiniteGroupClass.Hereditary T) (x : A ⧸ proCResidualCore T A) :
      residualQuotientContinuousMulEquiv hhereditary g x = x → x = 1 := by
    subst T
    exact hfixed m hm x
  exact hclass (FiniteGroupClass.pGroup p)
    (FiniteGroupClass.sigmaGroup_singleton_eq_pGroup p).symm
    (FiniteGroupClass.pGroup_hereditary p)

open EtaleFundamentalGroups ProCGroups.Abelian.MixedAbelianProSigma

private theorem no_periodic_classes_of_constant_restriction
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    (E : IntermediateField k κ) [IsSepClosure E κ]
    {C : Scheme} [CompactSpace C] [QuasiSeparatedSpace C] (c : C ⟶ Spec (.of k))
    [CompactSpace (pullback (specMap k E) c : Scheme)]
    [QuasiSeparatedSpace (pullback (specMap k E) c : Scheme)]
    [ConnectedSpace (pullback (specMap k κ) c : Scheme)]
    [ConnectedSpace (pullback (specMap E κ) (pullback.fst (specMap k E) c) : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (y' : Spec (.of Ω) ⟶ pullback (specMap E κ) (pullback.fst (specMap k E) c))
    (p : ℕ) [Fact p.Prime] (s : Gal(κ/E)) :
    let c' := pullback.fst (specMap k E) c
    let T := constantFieldTowerIso k κ E C c
    let y := y' ≫ T.hom
    (∀ (m : ℕ), 0 < m → ∀ x, geometricPrimaryGaloisAut E κ c' y' p (s ^ m) x = x → x = 1) →
    ∀ (m : ℕ), 0 < m → ∀ x,
      geometricPrimaryGaloisAut k κ c y p ((s.restrictScalars k) ^ m) x = x → x = 1 := by
  intro c' T y hfix m hm x hx
  let d := fieldExtensionComparisonConjugator k E κ ((y' ≫ pullback.snd (specMap E κ) c') ≫ c')
  let B := (TwoPrimeSet.primaryCongr p (constantGeometricGroupEquiv k κ E c y')).trans
    (geometricPrimaryGaloisAut k κ c y p d)
  obtain ⟨v, rfl⟩ := B.surjective x
  have hpower : (s ^ m).restrictScalars k = (s.restrictScalars k) ^ m :=
    map_pow (AlgEquiv.restrictScalarsHom k : Gal(κ/E) →* Gal(κ/k)) s m
  have he : B (geometricPrimaryGaloisAut E κ c' y' p (s ^ m) v) =
      geometricPrimaryGaloisAut k κ c y p ((s ^ m).restrictScalars k) (B v) :=
    constantGeometricPrimaryEquiv_action_strict k κ E c y' p (s ^ m) v
  rw [hpower] at he
  have hv : v = 1 := hfix m hm v (B.injective (he.trans hx))
  exact (congrArg B hv).trans B.map_one

/-- The proper quotient at the original open generic point has a
Frobenius with no nonidentity periodic classes, without requiring a
rational point on the original compactification. -/
theorem exists_proper_frobenius_no_periodic_primary_classes_without_section
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (p : ℕ) [Fact p.Prime] (U : OpenSubgroup Gal(κ/k)) :
    let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
    let : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated c
    let : IsIntegral (pullback (specMap k κ) c) :=
      IsIntegral.of_isIso (pullbackSymmetry c (specMap k κ)).hom
    ∀ (X : Scheme) [IsIntegral X] (j : X ⟶ pullback (specMap k κ) c) [IsOpenImmersion j]
      (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra X.functionField Ω]
      [IsSepClosure X.functionField Ω],
    let xi := X.genericExtensionMorphism Ω ≫ j
    let I := sigmaTorsionIndices ({p} : Set ℕ)
    ∃ (σ : Gal(κ/k)) (q : ℕ), σ ∈ U ∧ 1 < q ∧
      (∀ (n : I) (z : κ), z ^ (n.val : ℕ) = 1 → σ z = z ^ q) ∧
      ∀ (m : ℕ), 0 < m → ∀ x,
        geometricPrimaryGaloisAut k κ c xi p (σ ^ m) x = x → x = 1 := by
  intro hcompact hqs hI X hX j hj Ω hΩ hΩclosed hFΩ hsep xi I
  obtain ⟨E, hfinite, P, hP, _⟩ := Scheme.exists_finiteIntermediateField_section k κ c
  let : FiniteDimensional k E := hfinite
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let : Field.FG E := FieldTheory.fg_of_finiteDimensional k E (inferInstance : Field.FG k)
  let : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  let : IsAlgClosure E κ := ⟨inferInstance, inferInstance⟩
  let a := specMap k E
  let ψ := specMap E κ
  let C' := pullback a c
  let c' : C' ⟶ Spec (.of E) := pullback.fst a c
  let : GeometricallyIntegral c' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @GeometricallyIntegral) (IsPullback.of_hasPullback a c).flip inferInstance
  let : IsProper c' := inferInstance
  let : SmoothOfRelativeDimension 1 c' := inferInstance
  let : CompactSpace C' := QuasiCompact.compactSpace_of_compactSpace c'
  let : QuasiSeparatedSpace C' := quasiSeparatedSpace_of_quasiSeparated c'
  let T : pullback ψ c' ≅ pullback (specMap k κ) c := constantFieldTowerIso k κ E C c
  let hInv : IsIso T.inv := T.isIso_inv
  let : IsIntegral (pullback ψ c' : Scheme) := @IsIntegral.of_isIso _ _ hI T.inv hInv
  let ε : SchemeHomOver (𝟙 (Spec (.of E))) c' :=
    ⟨pullback.lift (𝟙 _) P ((Category.id_comp a).trans hP.symm), pullback.lift_fst _ _ _⟩
  obtain ⟨D, ⟨hD⟩, hsmooth, hproper, hconn⟩ := exists_representsRelSubPic_of_field E c' ε
  let : Smooth D.toBase := hsmooth
  let : IsProper D.toBase := hproper
  let : GeometricallyConnected D.toBase := hconn
  let R : Gal(κ/E) →ₜ* Gal(κ/k) :=
    (ContinuousMonoidHom.subtype E.fixingSubgroup).comp
      (ContinuousMonoidHom.ofClass
        (KummerTheory.fixingSubgroupContinuousEquiv E).symm)
  have hR (s : Gal(κ/E)) : R s = s.restrictScalars k := by
    ext a
    exact KummerTheory.fixingSubgroupEquiv_symm_apply E s a
  let U' := U.comap R.toMonoidHom R.continuous
  let j' : X ⟶ pullback ψ c' := j ≫ T.inv
  let hOpen : IsOpenImmersion j' := IsOpenImmersion.comp j T.inv
  obtain ⟨s, q, hs, hq, hroot, hfix⟩ :=
    exists_proper_frobenius_no_periodic_primary_classes_at_open_generic
      E κ c' ε D hD p U' X j' (_hOpen := hOpen) Ω
  refine ⟨R s, q, hs, hq, (fun n z hz => ?_), ?_⟩
  · rw [hR]
    exact hroot n z hz
  · have hpoint : (X.genericExtensionMorphism Ω ≫ j') ≫ T.hom = xi := by
      simp only [j', xi, Category.assoc, T.inv_hom_id, Category.comp_id]
    let y' := X.genericExtensionMorphism Ω ≫ j'
    have hlocal := no_periodic_classes_of_constant_restriction k κ E c y' p s hfix
    change ∀ (m : ℕ), 0 < m → ∀ x,
      geometricPrimaryGaloisAut k κ c (y' ≫ T.hom) p ((s.restrictScalars k) ^ m) x = x →
        x = 1 at hlocal
    rw [show y' ≫ T.hom = xi from hpoint, ← hR s] at hlocal
    exact hlocal

end ProperCurve

end AnabelianGeometry.WeightFiltration
