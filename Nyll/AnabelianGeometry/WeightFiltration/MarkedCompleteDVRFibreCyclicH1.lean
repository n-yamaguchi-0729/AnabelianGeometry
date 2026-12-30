/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedRelativeFibreCyclicH1
public import Nyll.ValuedFieldTheory.Valuation.Henselian.GeometricFibreRootsLabels
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1ClosedFibreSurjectivity
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1ProperGenericFibre
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-! # Cyclic classes on both geometric fibres of a marked complete mixed-characteristic curve -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory Limits
open EtaleFundamentalGroups EtaleFundamentalGroups.Cohomology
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

/-- Cyclic classes of order prime to the residue characteristic lift to
the original open of a marked mixed-characteristic family. -/
theorem markedCompleteDVR_constantCohomologyPullback_cyclic_surjective
    {E L : Type} [Field E] [Field L] [IsAlgClosed L] [Algebra E L]
    (R : ValuationSubring E) [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    [Algebra R L] [IsScalarTower R E L]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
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
    (n : ℕ+) (hcop : Nat.Coprime p (n : ℕ)) :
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
      rw [map_natCast]
      exact fun hz ↦ ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hcop)
        ((CharP.cast_eq_zero_iff k p (n : ℕ)).mp hz))
  have hinj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R E L]
    exact (algebraMap E L).injective.comp (IsFractionRing.injective R E)
  obtain ⟨hB, μs, μη, hs, hη⟩ :=
    R.exists_geometricFibreRootsEquiv (algebraMap R L) hinj n hn
  let : Finite (rootsOfUnity (n : ℕ) R) := hB
  let B := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) R))
  let : Finite B := inferInstanceAs (Finite (Additive (rootsOfUnity (n : ℕ) R)))
  have hCard : Nat.card B = (n : ℕ) := by
    let ns : ℕ := n
    let : NeZero ns := ⟨n.ne_zero⟩
    let hsUnit : IsUnit (ns : k) := by simpa only [map_natCast] using hn.map (IsLocalRing.residue R)
    let : NeZero (ns : k) := ⟨hsUnit.ne_zero⟩
    change Nat.card (rootsOfUnity ns R) = ns
    exact (Nat.card_congr μs.toEquiv).trans (HasEnoughRootsOfUnity.natCard_rootsOfUnity k n)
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
  have hLη : Function.Surjective (constantCohomologyPullback (pullback.fst c η) B 1) :=
    constantFiniteH1Pullback_properComplete_geometricGenericFiber_surjective R E L p c B
      (hCard.symm ▸ hcop) x₁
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

end AnabelianGeometry.WeightFiltration
