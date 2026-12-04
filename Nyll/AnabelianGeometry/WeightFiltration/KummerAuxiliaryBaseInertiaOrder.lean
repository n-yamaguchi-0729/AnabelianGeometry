/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.KummerAuxiliaryProduct

/-! # The inertia image of the Kummer contrast cover at the base mark -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory SchemeTheory
open EtaleFundamentalGroups.Cohomology EtaleFundamentalGroups.Inertia
open AnabelianGeometry.FiniteField

namespace AnabelianGeometry.WeightFiltration

/-- At the base mark all contrast characters coincide on actual inertia.
Their joint image is therefore identified with a single group of roots. -/
theorem natCard_markedKummerContrasts_baseInertia
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) (n : ℕ+)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j) (hn : IsUnit ((n : ℕ) : K))
    [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField = (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    {I : Type} [DecidableEq I] [Nontrivial I] (base : I) (v : M.openBoundaryPlaces j)
    [Algebra v.val.toValuationSubring Ω] [IsScalarTower v.val.toValuationSubring F Ω]
    [Algebra K Ω] [IsScalarTower K v.val.toValuationSubring Ω]
    (Q : Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω)) [Q.IsMaximal]
    (a : {k : I // k ≠ base} → FiniteKummerH1 K X n) :
    let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    let : TopologicalSpace (rootsOfUnity (n : ℕ) K) := ⊥
    let x := Spec.algebraMap X.functionField Ω ≫ X.fromSpecStalk (genericPoint X)
    let B := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K))
    let χ (k : {k : I // k ≠ base}) := h1Character B x (a k)
    (∀ k, finiteResidue M n j hj hn x (a k) v = markedKummerContrast n base k base) →
    Nat.card ((genericPlaceInertia X v.val Q).map (kummerProductCharacter χ).toMonoidHom) = n := by
  intro hn₀ topology x B χ hResidue
  let : NeZero ((n : ℕ) : K) := ⟨hn.ne_zero⟩
  let : DiscreteTopology (rootsOfUnity (n : ℕ) K) := ⟨rfl⟩
  let J := {k : I // k ≠ base}
  let D := genericPlaceInertia X v.val Q
  let G := Aut (FiniteEtale.fiber x)
  let C := rootsOfUnity (n : ℕ) K
  let H := D.map (kummerProductCharacter χ).toMonoidHom
  obtain ⟨i, hi⟩ := exists_ne base
  let k₀ : J := ⟨i, hi⟩
  have hNeg (k : J) : finiteResidue M n j hj hn x (a k) v = -1 := by
    rw [hResidue]
    simp only [markedKummerContrast, Pi.sub_apply, Pi.single_eq_of_ne k.property.symm,
      Pi.single_eq_same, zero_sub]
  have hχneg (c : FiniteKummerH1 K X n) (g : G) :
      h1Character B x (-c) g = (h1Character B x c g)⁻¹ := by
    have h := DFunLike.congr_fun (h1Character_add B x c (-c)) g
    change h1Character B x (c + (-c)) g =
      (h1Character B x c g) * (h1Character B x (-c) g) at h
    rw [add_neg_cancel,
      DFunLike.congr_fun ((h1Character_eq_one_iff B x (0 : FiniteKummerH1 K X n)).mpr rfl) g] at h
    apply mul_left_cancel (a := h1Character B x c g)
    exact h.symm.trans (mul_inv_cancel _).symm
  have hχsub (c d : FiniteKummerH1 K X n) (g : G) :
      h1Character B x (c - d) g = h1Character B x c g / h1Character B x d g := by
    rw [sub_eq_add_neg]
    have h := DFunLike.congr_fun (h1Character_add B x c (-d)) g
    change h1Character B x (c + (-d)) g =
      (h1Character B x c g) * (h1Character B x (-d) g) at h
    rw [h, hχneg, div_eq_mul_inv]
  have hsame (g : G) (hg : g ∈ D) (k : J) : χ k g = χ k₀ g := by
    have hzero : finiteResidue M n j hj hn x (a k - a k₀) v = 0 := by
      rw [map_sub, Pi.sub_apply, hNeg, hNeg, sub_self]
    have hk :=
      (finiteResidue_apply_eq_zero_iff_inertia_le_ker_of_isUnit M n j hj hn hfield v Q
        (a k - a k₀)).mp hzero hg
    change h1Character B x (a k - a k₀) g = 1 at hk
    rw [hχsub] at hk
    exact div_eq_one.mp hk
  have hres : finiteResidue M n j hj hn x (-a k₀) v = 1 := by
    rw [map_neg, Pi.neg_apply, hNeg, neg_neg]
  have htop := finiteResidue_apply_eq_one_imp_inertia_map_eq_top M n j hj hn hfield v Q
    (-a k₀) hres
  let ev : H → C := fun x ↦ x.val k₀
  have hev_inj : Function.Injective ev := by
    intro y z he
    obtain ⟨y, ⟨g, hg, rfl⟩⟩ := y
    obtain ⟨z, ⟨g', hg', rfl⟩⟩ := z
    apply Subtype.ext
    funext k
    change χ k g = χ k g'
    exact (hsame g hg k).trans (he.trans (hsame g' hg' k).symm)
  have hev_surj : Function.Surjective ev := by
    intro ζ
    have hmem : ζ⁻¹ ∈ (genericPlaceInertia X v.val Q).map
        (h1Character B x (-a k₀)).toMonoidHom := by rw [htop]; trivial
    obtain ⟨g, hg, hζ⟩ := hmem
    change h1Character B x (-a k₀) g = ζ⁻¹ at hζ
    rw [hχneg] at hζ
    exact ⟨⟨(kummerProductCharacter χ) g, ⟨g, hg, rfl⟩⟩, inv_injective hζ⟩
  exact (Nat.card_congr (Equiv.ofBijective ev ⟨hev_inj, hev_surj⟩)).trans
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity K (n : ℕ))

end AnabelianGeometry.WeightFiltration
