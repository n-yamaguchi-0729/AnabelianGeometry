module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.NamedRationalCyclicCoverConfiguration
public import Nyll.AnabelianGeometry.KummerTheory.NormalizedBareCyclicDeckCharacter
public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicBaseLabels

/-! # The original arithmetic cyclic cover and its literal split labels -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProjSpace
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open AlgebraicGeometry.FiniteEtale AlgebraicCurve AlgebraicCurve.RationalFunctionField
open AnabelianGeometry.ProjectiveLine AnabelianGeometry.WeightFiltration
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] Classical.decEq MvPolynomial.gradedAlgebra Polynomial.algebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj rationalConfigurationOriginalFieldAlgebra

/-- The original arithmetic normalization has the literal split cover chart
supplied by the chosen finite roots, with every label and the power map retained. -/
theorem exists_splitArithmeticCyclicChart
    (k : Type) [Field k] [CharZero k]
    (s : Finset (Projectivization k (k × k))) (b : s)
    (r : {a : s // a ≠ b} → k) (hInf : b.val = infinityPoint)
    (hAff : ∀ i, i.val.val = affinePoint (r i))
    (n : ℕ+) [HasEnoughRootsOfUnity k (n : ℕ)]
    (a : {i : s // i ≠ b} → k) (ha : ∀ i, a i ^ (n : ℕ) = r i)
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n)
    (hu : (u.val : RatFunc k) = RatFunc.X) :
    let X : Scheme := (rationalConfigurationOpen s : Scheme)
    let W := rationalConfigurationArithmeticCyclicCover k s n u
    let c := rationalConfigurationArithmeticFunctionFieldEquiv k s
    ∃ (T : Finset (Projectivization k (k × k)))
      (J : W.left ≅ (rationalConfigurationOpen T : Scheme))
      (q : (rationalConfigurationOpen T : Scheme) ⟶ X),
      J.hom ≫ q = W.hom ∧
      q ≫ ((rationalConfigurationOpen s).ι ≫ π k 1) =
        (rationalConfigurationOpen T).ι ≫ π k 1 ∧
      let : IsConnected W := finiteEtale_isConnected_of_leftIso W J
      let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
      let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
      let i := J.hom ≫ (rationalConfigurationOpen T).ι
      let C := (projectiveLineRatFuncModel k).ffEquiv.trans
        i.functionFieldRingEquivOfIsOpenImmersion
      (∀ z, C.symm (algebraMap X.functionField W.left.functionField (c z)) =
        ratFuncPowerHom k n n.pos z) ∧
      ∃ E : Finset k,
        (infinityPoint : Projectivization k (k × k)) ∈ T ∧
        (∀ z, affinePoint z ∈ T ↔ z ∈ E) ∧
        (∀ i (z : k), z ^ (n : ℕ) = r i → z ∈ E) ∧
        ∀ z : E, ∃ i, z.val ^ (n : ℕ) = r i := by
  intro X W c
  let M := projectiveLineRatFuncModel k
  let j : X ⟶ M.C := (rationalConfigurationOpen s).ι
  let hj : DenseRange j := rationalConfigurationOpen_denseRange k s
  let hn : IsUnit ((n : ℕ) : k) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero)
  let S := M.openBoundaryPlaces j
  let hi := M.place_not_mem_openBoundaryPlaces j
  let : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (rationalConfigurationOpen s).ι)
  let : QuasiCompact j := inferInstanceAs (QuasiCompact (rationalConfigurationOpen s).ι)
  let : QuasiSeparated j := inferInstanceAs (QuasiSeparated (rationalConfigurationOpen s).ι)
  obtain ⟨hInfPlace, hFinPlace, hValues⟩ := rationalConfiguration_arithmeticCyclicBaseLabels
    s b r hInf hAff
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (n : ℕ)
  have hvalues : ∀ V : S, V.val.ord (u.val : RatFunc k) < 0 ∨
      ∃ i, V.val.HasValue (u.val : RatFunc k) (r i) := by
    rw [hu]
    exact hValues
  obtain ⟨e, _, hCoeff, p, hBase, _, _, _, _, hPlaces, T, hT, J, q, hJ, hq, hGeneric⟩ :=
    namedRationalCyclicCover_exists_rationalConfiguration j hj n S u hi hn hu ζ hζ r a ha hvalues
  refine ⟨T, J, q, hJ, ?_, ?_, ?_⟩
  · let iT : (rationalConfigurationOpen T : Scheme) ⟶ M.C := (rationalConfigurationOpen T).ι
    have hq' : q ≫ j = iT ≫ p := hq
    change q ≫ j ≫ M.toBase = iT ≫ M.toBase
    calc
      q ≫ j ≫ M.toBase = (q ≫ j) ≫ M.toBase := (Category.assoc q j M.toBase).symm
      _ = (iT ≫ p) ≫ M.toBase := congrArg (· ≫ M.toBase) hq'
      _ = iT ≫ p ≫ M.toBase := Category.assoc iT p M.toBase
      _ = iT ≫ M.toBase := congrArg (iT ≫ ·) hBase
  · exact rationalConfiguration_normalizedCyclicCover_power k s T n u J e hCoeff hGeneric
  · let Y := (pullback p j : Scheme)
    have hnonempty : Nonempty Y := by
      have hFinite : {r : k | affinePoint r ∈ T}.Finite :=
        T.finite_toSet.preimage affinePoint_injective.injOn
      obtain ⟨z, hz⟩ := hFinite.exists_notMem
      have hRange : projectiveRationalPoint (affinePoint z) ∈ Set.range (pullback.fst p j) :=
        not_not.mp (fun h => hz ((hT _).mpr h))
      obtain ⟨y, _⟩ := hRange
      exact ⟨y⟩
    let : Nonempty Y := hnonempty
    obtain ⟨E, hE, hmem, hroot⟩ :=
      exists_namedCyclicCover_finiteCoordinates j p n hPlaces r hFinPlace
    exact ⟨E, namedCyclicCover_infinity_mem j p n T hT hPlaces hInfPlace,
      fun z => (namedOpenAffineProjectiveLabel_mem_iff (pullback.fst p j) T hT z).trans
        (hE z).symm, hmem, hroot⟩

end AnabelianGeometry.KummerTheory
