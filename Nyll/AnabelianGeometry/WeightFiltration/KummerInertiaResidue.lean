/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.PrimeToCharResidues

/-! # Surjectivity of one Kummer inertia coordinate -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Cohomology EtaleFundamentalGroups.Inertia
open AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.FiniteField

/-- For any exponent, a character having residue one has full inertia image
if vanishing of the original residue detects trivial restriction. -/
theorem subgroup_map_eq_top_of_residue_one
    {A G C : Type*} [AddCommGroup A] [Group G] [Group C] [Finite C]
    (n : ℕ) (hcard : Nat.card C = n) (residue : A →+ ZMod n)
    (χ : A → G →* C) (I : Subgroup G)
    (hpow : ∀ (d : ℕ) (a : A) (g : G), χ (d • a) g = χ a g ^ d)
    (hzero : ∀ a, residue a = 0 ↔ I ≤ (χ a).ker)
    (x : A) (hx : residue x = 1) :
    I.map (χ x) = ⊤ := by
  let H := I.map (χ x)
  by_contra hH
  have hlt : Nat.card H < n :=
    (Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hH)).trans_eq
      (Subgroup.card_top.trans hcard)
  have hker : I ≤ (χ (Nat.card H • x)).ker := by
    intro g hg
    let y : H := ⟨χ x g, ⟨g, hg, rfl⟩⟩
    have hy : (χ x g) ^ Nat.card H = 1 :=
      congrArg (fun z : H ↦ (z : C)) (pow_card_eq_one' (x := y))
    exact (hpow (Nat.card H) x g).trans hy
  have hz := (hzero (Nat.card H • x)).mpr hker
  rw [map_nsmul, hx, nsmul_eq_mul, mul_one] at hz
  exact hlt.not_ge (Nat.le_of_dvd Nat.card_pos
    ((ZMod.natCast_eq_zero_iff (Nat.card H) n).mp hz))

/-- A marked residue one gives the full group of actual roots even when
the invertible exponent is composite. -/
theorem finiteResidue_apply_eq_one_imp_inertia_map_eq_top
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) (n : ℕ+)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hn : IsUnit ((n : ℕ) : K))
    [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField = (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    (p : M.openBoundaryPlaces j) [Algebra p.val.toValuationSubring Ω]
    [IsScalarTower p.val.toValuationSubring F Ω]
    [Algebra K Ω] [IsScalarTower K p.val.toValuationSubring Ω]
    (Q : Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω)) [Q.IsMaximal]
    (x : FiniteKummerH1 K X n) :
    let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    let : TopologicalSpace (rootsOfUnity (n : ℕ) K) := ⊥
    let η := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω))
    let basePoint := η ≫ X.fromSpecStalk (genericPoint X)
    finiteResidue M n j hj hn basePoint x p = 1 →
      (genericPlaceInertia X p.val Q).map
        (h1Character (AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K)))
          basePoint x).toMonoidHom = ⊤ := by
  intro nn topology η basePoint hx
  let : NeZero ((n : ℕ) : K) := ⟨hn.ne_zero⟩
  let : DiscreteTopology (rootsOfUnity (n : ℕ) K) := ⟨rfl⟩
  let C := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K))
  let r := (Pi.evalAddMonoidHom (fun _ : M.openBoundaryPlaces j ↦ ZMod (n : ℕ)) p).comp
    (finiteResidue M n j hj hn basePoint)
  let χ (a : FiniteKummerH1 K X n) :
      Aut (FiniteEtale.fiber basePoint) →* rootsOfUnity (n : ℕ) K :=
    (h1Character C basePoint a).toMonoidHom
  have hpow (d : ℕ) (a : FiniteKummerH1 K X n) (g : Aut (FiniteEtale.fiber basePoint)) :
      χ (d • a) g = χ a g ^ d := by
    induction d with
    | zero =>
      rw [zero_nsmul, pow_zero]
      exact DFunLike.congr_fun ((h1Character_eq_one_iff C basePoint
        (0 : FiniteKummerH1 K X n)).mpr rfl) g
    | succ d ih =>
      have h := DFunLike.congr_fun (h1Character_add C basePoint (d • a) a) g
      change χ (d • a + a) g = χ (d • a) g * χ a g at h
      rw [succ_nsmul, pow_succ]
      exact h.trans (congrArg (fun z : rootsOfUnity (n : ℕ) K ↦ z * χ a g) ih)
  exact subgroup_map_eq_top_of_residue_one (n : ℕ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity K (n : ℕ)) r χ (genericPlaceInertia X p.val Q) hpow
    (fun a ↦ finiteResidue_apply_eq_zero_iff_inertia_le_ker_of_isUnit M n j hj hn hfield p Q a) x hx

end AnabelianGeometry.FiniteField
