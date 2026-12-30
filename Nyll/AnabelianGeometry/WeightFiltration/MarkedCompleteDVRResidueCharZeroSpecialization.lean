/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedRelativeFibreCyclicH1
public import Nyll.ValuedFieldTheory.Valuation.Henselian.GeometricFibreRootsLabels
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1ClosedFibreSurjectivity
public import Nyll.EtaleFundamentalGroups.Cohomology.SigmaAbelianFibreSpecialization
public import Nyll.EtaleFundamentalGroups.Cohomology.MarkedFibreH1Injectivity
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1ProperSpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperEquicharacteristicZeroSpecialization
public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualEquivalence
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-! # Abelian specialization of a marked complete DVR in residue characteristic zero -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open CategoryTheory.PreGaloisCategory ProCGroups ProCGroups.Abelian ProCGroups.ProC
open EtaleFundamentalGroups EtaleFundamentalGroups.Cohomology EtaleFundamentalGroups.Tame
open NeronModelInfra GoodReductionJacobian

namespace AnabelianGeometry.WeightFiltration

private def geometricFibreCoefficient (k L : Type) : Bool → Type
  | false => k
  | true => L

private instance coefficientField
    (k L : Type) [Field k] [Field L] (b : Bool) :
    Field (geometricFibreCoefficient k L b) :=
  match b with
  | false => ‹Field k›
  | true => ‹Field L›

private theorem coefficient_isAlgClosed
    (k L : Type) [Field k] [Field L] [IsAlgClosed k] [IsAlgClosed L] (b : Bool) :
    IsAlgClosed (geometricFibreCoefficient k L b) := by
  cases b
  · exact ‹IsAlgClosed k›
  · exact ‹IsAlgClosed L›

/-- Every geometric cyclic class lifts to the original open of a marked
complete residue-characteristic-zero family. -/
theorem markedCompleteDVR_constantCohomologyPullback_cyclic_surjective_residueCharZero
    {E L : Type} [Field E] [Field L] [IsAlgClosed L] [Algebra E L]
    (R : ValuationSubring E) [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    [Algebra R L] [IsScalarTower R E L]
    [CharZero (IsLocalRing.ResidueField R)]
    {C : Scheme} [IsIntegral C] {c : C ⟶ Spec (.of R)}
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (hPic : RelPicard.RepresentsRelSubPic c ε (RelPicard.algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    {I : Type} [Finite I] (i₀ : I) (m : I → SchemeHomOver (𝟙 (Spec (.of R))) c)
    (hDistinct : ∀ i k, i ≠ k → Disjoint (Set.range (m i).val) (Set.range (m k).val))
    {U : Scheme} [U.IsSeparated] [ConnectedSpace U]
    (l : U ⟶ C) [IsOpenImmersion l] [QuasiCompact l]
    (hRange : (Set.range l)ᶜ = ⋃ i, Set.range (m i).val)
    (n : ℕ+) :
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let η := Spec.algebraMap R L
    let A := AddCommGrpCat.of (ZMod (n : ℕ))
    Nonempty (pullback s (l ≫ c) : Scheme) →
    Nonempty (pullback η (l ≫ c) : Scheme) →
    Function.Surjective (constantCohomologyPullback (pullback.snd s (l ≫ c)) A 1) ∧
    Function.Surjective (constantCohomologyPullback (pullback.snd η (l ≫ c)) A 1) := by
  intro s η A hXs hXη
  let k := IsLocalRing.ResidueField R
  have hn : IsUnit ((n : ℕ) : R) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit ((n : ℕ) : R)).mp (by
      rw [map_natCast, Nat.cast_ne_zero]
      exact n.ne_zero)
  have hinj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R E L]
    exact (algebraMap E L).injective.comp (IsFractionRing.injective R E)
  obtain ⟨hB, μs, μη, hs, hη⟩ :=
    R.exists_geometricFibreRootsEquiv (algebraMap R L) hinj n hn
  let : Finite (rootsOfUnity (n : ℕ) R) := hB
  let B := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) R))
  let : Finite B := inferInstanceAs (Finite (Additive (rootsOfUnity (n : ℕ) R)))
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : GeometricallyConnected c :=
    AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible c
  let C₀ := pullback c s
  let C₁ := pullback c η
  let : IsIntegral C₀ := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd c s)
  let : IsIntegral C₁ := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd c η)
  let x₀ := C₀.genericExtensionMorphism (SeparableClosure C₀.functionField)
  let x₁ := C₁.genericExtensionMorphism (SeparableClosure C₁.functionField)
  have hRes : s = Spec.map (CommRingCat.ofHom (RingHom.id k)) ≫
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) := by
    simp only [s, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  have hLs : Function.Surjective (constantCohomologyPullback (pullback.fst c s) B 1) :=
    constantFiniteH1Pullback_properComplete_geometricClosedFiber_surjective R c s (RingHom.id k)
      hRes x₀
  have hLη : Function.Surjective (constantCohomologyPullback (pullback.fst c η) B 1) := by
    let g := pullback.fst c η
    let a := fundamentalGroupHom g x₁
    have ha := fundamentalGroupHom_properComplete_generic_residueCharZero_bijective R E L c x₁
    let Q := ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
      a.toMonoidHom a.continuous_toFun ha
    exact constantFiniteH1Pullback_surjective_of_fundamentalGroupEquiv g x₁ Q (fun _ => rfl)
  let K := geometricFibreCoefficient k L
  let : ∀ b, Field (K b) := coefficientField k L
  let : ∀ b, IsAlgClosed (K b) := coefficient_isAlgClosed k L
  let e (b : Bool) : R →+* K b := by
    cases b
    · exact IsLocalRing.residue R
    · exact algebraMap R L
  let μ (b : Bool) : rootsOfUnity (n : ℕ) R ≃* rootsOfUnity (n : ℕ) (K b) := by
    cases b
    · exact μs
    · exact μη
  have hμ (b : Bool) (ζ : rootsOfUnity (n : ℕ) R) :
      μ b ζ = restrictRootsOfUnity (e b) (n : ℕ) ζ := by
    cases b
    · exact hs ζ
    · exact hη ζ
  let z (b : Bool) := Spec.map (CommRingCat.ofHom (e b))
  have hX (b : Bool) : Nonempty (pullback (z b) (l ≫ c) : Scheme) := by
    cases b
    · exact hXs
    · exact hXη
  have hProper (b : Bool) :
      Function.Surjective (constantCohomologyPullback (pullback.fst c (z b)) B 1) := by
    cases b
    · exact hLs
    · exact hLη
  have hOpen := markedRelative_constantCohomologyPullback_cyclic_surjective_of_rootLabels
    hPic i₀ m hDistinct l hRange n hn K e μ hμ hX hProper
  exact ⟨hOpen false, hOpen true⟩

variable {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
  (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [HenselianRing R (IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Algebra R L] [IsScalarTower R E L]
  [CharZero (IsLocalRing.ResidueField R)]
  {C : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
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
/-- Specialization through the original complete strict model of residue
characteristic zero identifies the actual abelian pro-Sigma geometric groups. -/
theorem exists_markedCompleteDVR_abelianSpecialization_residueCharZero
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (hPic : RelPicard.RepresentsRelSubPic c ε (RelPicard.algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    {J : Type} [Finite J] (i₀ : J) (m : J → SchemeHomOver (𝟙 (Spec (.of R))) c)
    (hDistinct : ∀ i j, i ≠ j → Disjoint (Set.range (m i).val) (Set.range (m j).val))
    (hRange : (Set.range O.ι)ᶜ = ⋃ i, Set.range (m i).val)
    (t : fiber (x ≫ g) ≅ fiber (y ≫ h)) (sigma : Set ℕ) :
    ∃ (e : AbelianProSigmaQuotient sigma (Aut (fiber y)) ≃ₜ*
          AbelianProSigmaQuotient sigma (Aut (fiber (y ≫ h))))
      (sp : AbelianProSigmaQuotient sigma (Aut (fiber x)) ≃ₜ*
          AbelianProSigmaQuotient sigma (Aut (fiber y))),
      (∀ v : Aut (fiber y), e (AbelianProSigmaQuotient.mk sigma _ v) =
        AbelianProSigmaQuotient.mk sigma _ (fundamentalGroupHom h y v)) ∧
      ∀ v : Aut (fiber x), e (sp (AbelianProSigmaQuotient.mk sigma _ v)) =
        AbelianProSigmaQuotient.mk sigma _
          ((continuousConjAut t) (fundamentalGroupHom g x v)) := by
  let : IsIntegral U := isIntegral_of_isOpenImmersion O.ι
  let : Scheme.IsSeparated (O : Scheme) := ⟨by
    rw [← terminal.comp_from (O.ι ≫ c)]
    infer_instance⟩
  let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  let : IsNoetherian C := ⟨⟩
  let : QuasiCompact O.ι := inferInstance
  have hInv (n : sigmaTorsionIndices sigma) : IsUnit ((n.val : ℕ) : R) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit ((n.val : ℕ) : R)).mp (by
      rw [map_natCast, Nat.cast_ne_zero]
      exact n.val.ne_zero)
  have hSurj (n : sigmaTorsionIndices sigma) :
      Function.Surjective (constantCohomologyPullback
        h (AddCommGrpCat.of (ZMod (n.val : ℕ))) 1) ∧
      Function.Surjective (constantCohomologyPullback
        g (AddCommGrpCat.of (ZMod (n.val : ℕ))) 1) :=
    markedCompleteDVR_constantCohomologyPullback_cyclic_surjective_residueCharZero R hPic i₀ m
      hDistinct O.ι hRange n.val inferInstance inferInstance
  have hη (n : sigmaTorsionIndices sigma) :
      Function.Bijective (constantCohomologyPullback g (AddCommGrpCat.of (ZMod (n.val : ℕ))) 1) :=
    ⟨marked_constantCohomologyPullback_cyclic_injective (.of R) C c I O hO n.val (hInv n) η x,
      (hSurj n).2⟩
  have hs (n : sigmaTorsionIndices sigma) :
      Function.Bijective (constantCohomologyPullback h (AddCommGrpCat.of (ZMod (n.val : ℕ))) 1) :=
    ⟨marked_constantCohomologyPullback_cyclic_injective (.of R) C c I O hO n.val (hInv n) s y,
      (hSurj n).1⟩
  exact exists_abelianProSigmaSpecialization_of_cyclicH1_bijective g h x y t L sigma
    (fun n ↦ by simpa only [map_natCast] using (hInv n).map (algebraMap R L)) hη hs

variable {Xₛ : Scheme} [IsIntegral Xₛ] [IsIntegral (Limits.pullback
  (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) (O.ι ≫ c))]


include I hO in
/-- In residue characteristic zero the actual abelian specialization
identifies the geometric generic and closed tame abelian pro-Sigma quotients
for every set of primes. Both maps use the same path to the total space. -/
theorem exists_markedCompleteDVR_tameAbelianSpecialization_residueCharZero
    (cₛ : Xₛ ⟶ Spec (.of (IsLocalRing.ResidueField R))) [SmoothOfRelativeDimension 1 cₛ]
    (jₛ : Limits.pullback s (O.ι ≫ c) ⟶ Xₛ) [IsOpenImmersion jₛ]
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (hPic : RelPicard.RepresentsRelSubPic c ε (RelPicard.algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    {J : Type} [Finite J] (i₀ : J) (m : J → SchemeHomOver (𝟙 (Spec (.of R))) c)
    (hDistinct : ∀ i j, i ≠ j → Disjoint (Set.range (m i).val) (Set.range (m j).val))
    (hRange : (Set.range O.ι)ᶜ = ⋃ i, Set.range (m i).val)
    (t : fiber (x ≫ g) ≅ fiber (y ≫ h)) (sigma : Set ℕ) :
    ∃ (e : AbelianProSigmaQuotient sigma (π₁ᵗ(cₛ, jₛ, y)) ≃ₜ*
          AbelianProSigmaQuotient sigma (Aut (fiber (y ≫ h))))
      (sp : AbelianProSigmaQuotient sigma (Aut (fiber x)) ≃ₜ*
          AbelianProSigmaQuotient sigma (π₁ᵗ(cₛ, jₛ, y))),
      (∀ v : Aut (fiber y),
        e (AbelianProSigmaQuotient.mk sigma _ (tameProjection cₛ jₛ y v)) =
          AbelianProSigmaQuotient.mk sigma _ (fundamentalGroupHom h y v)) ∧
      ∀ v : Aut (fiber x), e (sp (AbelianProSigmaQuotient.mk sigma _ v)) =
        AbelianProSigmaQuotient.mk sigma _
          ((continuousConjAut t) (fundamentalGroupHom g x v)) := by
  obtain ⟨e, sp, he, hsp⟩ := exists_markedCompleteDVR_abelianSpecialization_residueCharZero
    R c I O hO x y hPic i₀ m hDistinct hRange t sigma
  let q := residualQuotientContinuousMulEquiv
    (FiniteGroupClass.sigmaGroup_fullFormation sigma).hereditary
    (TopologicalAbelianization.congr (tameProjectionEquivOfCharZero cₛ jₛ y))
  have hq (v : Aut (fiber y)) : q (AbelianProSigmaQuotient.mk sigma _ v) =
      AbelianProSigmaQuotient.mk sigma _ (tameProjection cₛ jₛ y v) := rfl
  refine ⟨q.symm.trans e, sp.trans q, ?_, ?_⟩
  · intro v
    change e (q.symm (AbelianProSigmaQuotient.mk sigma _ (tameProjection cₛ jₛ y v))) = _
    rw [← hq v, q.symm_apply_apply]
    exact he v
  · intro v
    let z := sp (AbelianProSigmaQuotient.mk sigma _ v)
    exact (congrArg e (q.symm_apply_apply z)).trans (hsp v)

end AnabelianGeometry.WeightFiltration
