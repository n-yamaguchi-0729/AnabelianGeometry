/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Pi
public import Nyll.AnabelianGeometry.WeightFiltration.KummerInertiaResidue
public import Nyll.EtaleFundamentalGroups.Cohomology.H1CharacterPullback
public import Nyll.EtaleFundamentalGroups.Cohomology.H1Naturality
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteQuotientRealization

/-! # Actual product characters of auxiliary Kummer covers -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory CategoryTheory.PreGaloisCategory SchemeTheory
open EtaleFundamentalGroups.Cohomology EtaleFundamentalGroups.Inertia
open AnabelianGeometry.FiniteField
open scoped BigOperators

namespace AnabelianGeometry.WeightFiltration

/-- The difference of the two marked residues used for one auxiliary coordinate. -/
def markedKummerContrast {I : Type*} [DecidableEq I]
    (n : ℕ) (base : I) (i : {j : I // j ≠ base}) : I → ZMod n :=
  Pi.single i.val 1 - Pi.single base 1

/-- The actual balance relation needed for the signed horizontal root. -/
theorem sum_markedKummerContrast {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) (base : I) (i : {j : I // j ≠ base}) :
    ∑ j, markedKummerContrast n base i j = 0 := by
  simp only [markedKummerContrast, Pi.sub_apply, Finset.sum_sub_distrib,
    Fintype.sum_pi_single', sub_self]

theorem markedKummerContrast_apply_self {I : Type*} [DecidableEq I]
    (n : ℕ) (base : I) (i : {j : I // j ≠ base}) :
    markedKummerContrast n base i i.val = 1 := by
  simp only [markedKummerContrast, Pi.sub_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne i.property, sub_zero]

theorem markedKummerContrast_apply_other {I : Type*} [DecidableEq I]
    (n : ℕ) (base : I) {i j : {k : I // k ≠ base}} (h : i ≠ j) :
    markedKummerContrast n base j i.val = 0 := by
  have hv : i.val ≠ j.val := fun e ↦ h (Subtype.ext e)
  simp only [markedKummerContrast, Pi.sub_apply, Pi.single_eq_of_ne hv,
    Pi.single_eq_of_ne i.property, sub_self]

/-- The literal product of the original continuous finite characters. -/
def kummerProductCharacter {I G C : Type*} [Group G] [TopologicalSpace G]
    [Group C] [TopologicalSpace C] (χ : I → G →ₜ* C) : G →ₜ* (I → C) where
  toFun g i := χ i g
  map_one' := funext (fun i ↦ (χ i).map_one)
  map_mul' g h := funext (fun i ↦ (χ i).map_mul g h)
  continuous_toFun := continuous_pi (fun i ↦ (χ i).continuous_toFun)

/-- The original inertia has precisely its coordinate axis as joint image. -/
theorem kummerProductCharacter_inertia_map_eq_axis
    {I G C : Type*} [DecidableEq I] [Group G] [TopologicalSpace G]
    [Group C] [TopologicalSpace C] (χ : I → G →ₜ* C) (J : Subgroup G) (i : I)
    (hfull : J.map (χ i).toMonoidHom = ⊤)
    (hzero : ∀ k ≠ i, J ≤ (χ k).toMonoidHom.ker) :
    J.map (kummerProductCharacter χ).toMonoidHom =
      (MonoidHom.mulSingle (fun _ : I ↦ C) i).range := by
  have haxis (g : G) (hg : g ∈ J) :
      kummerProductCharacter χ g = Pi.mulSingle (M := fun _ : I ↦ C) i (χ i g) := by
    funext k
    change χ k g = Pi.mulSingle (M := fun _ : I ↦ C) i (χ i g) k
    by_cases hk : k = i
    · subst k
      simp only [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hk]
      exact (hzero k hk) hg
  apply le_antisymm
  · rintro v ⟨g, hg, rfl⟩
    exact ⟨χ i g, (haxis g hg).symm⟩
  · rintro v ⟨c, rfl⟩
    have hc : c ∈ J.map (χ i).toMonoidHom := hfull.symm ▸ Subgroup.mem_top c
    obtain ⟨g, hg, he⟩ := hc
    exact ⟨g, hg, (haxis g hg).trans (congrArg (Pi.mulSingle i) he)⟩

/-- The range contains the product once it contains each full coordinate axis. -/
theorem kummerProductCharacter_surjective_of_inertiaAxes
    {I G C : Type*} [Finite I] [DecidableEq I] [Group G] [TopologicalSpace G]
    [CommGroup C] [TopologicalSpace C] (χ : I → G →ₜ* C) (J : I → Subgroup G)
    (h : ∀ i, (J i).map (kummerProductCharacter χ).toMonoidHom =
      (MonoidHom.mulSingle (fun _ : I ↦ C) i).range) :
    Function.Surjective (kummerProductCharacter χ) := by
  let : Fintype I := Fintype.ofFinite I
  let φ := (kummerProductCharacter χ).toMonoidHom
  change Function.Surjective φ
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  intro z _
  rw [← Finset.univ_prod_mulSingle z]
  refine φ.range.prod_mem fun i _ ↦ ?_
  have hz : Pi.mulSingle i (z i) ∈ (J i).map φ := (h i).symm ▸ ⟨z i, rfl⟩
  obtain ⟨g, _, hg⟩ := hz
  exact ⟨g, hg⟩

/-- At an actual geometric place indexed by a nonbase mark, the classes
with the signed contrast residues realize the whole coordinate axis. -/
theorem markedKummerContrasts_actualInertia_axis
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) (n : ℕ+)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j) (hn : IsUnit ((n : ℕ) : K))
    [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField = (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    {I : Type} [DecidableEq I] (base : I) (v : I → M.openBoundaryPlaces j)
    (i : {k : I // k ≠ base})
    [Algebra (v i.val).val.toValuationSubring Ω]
    [IsScalarTower (v i.val).val.toValuationSubring F Ω]
    [Algebra K Ω] [IsScalarTower K (v i.val).val.toValuationSubring Ω]
    (Q : Ideal (normalizationCommAlgCat (v i.val).val.toValuationSubring Ω)) [Q.IsMaximal]
    (a : {k : I // k ≠ base} → FiniteKummerH1 K X n) :
    let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    let : TopologicalSpace (rootsOfUnity (n : ℕ) K) := ⊥
    let x := Spec.algebraMap X.functionField Ω ≫ X.fromSpecStalk (genericPoint X)
    let C := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K))
    let χ (k : {k : I // k ≠ base}) : Aut (FiniteEtale.fiber x) →ₜ* rootsOfUnity (n : ℕ) K :=
      h1Character C x (a k)
    (∀ k, finiteResidue M n j hj hn x (a k) (v i.val) = markedKummerContrast n base k i.val) →
    (genericPlaceInertia X (v i.val).val Q).map (kummerProductCharacter χ).toMonoidHom =
      (MonoidHom.mulSingle (fun _ : {k : I // k ≠ base} ↦ rootsOfUnity (n : ℕ) K) i).range := by
  intro hnzero topology x C χ hResidue
  apply kummerProductCharacter_inertia_map_eq_axis χ _ i
  · exact finiteResidue_apply_eq_one_imp_inertia_map_eq_top M n j hj hn hfield (v i.val) Q (a i)
      ((hResidue i).trans (markedKummerContrast_apply_self n base i))
  · intro k hk
    exact (finiteResidue_apply_eq_zero_iff_inertia_le_ker_of_isUnit
      M n j hj hn hfield (v i.val) Q (a k)).mp
      ((hResidue k).trans (markedKummerContrast_apply_other n base (Ne.symm hk)))

/-- The original normalized prime at each nonbase mark supplies one
axis. Together the actual contrast classes give a surjective character on
the original geometric fundamental group. -/
theorem markedKummerContrasts_joint_surjective
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) (n : ℕ+)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j) (hn : IsUnit ((n : ℕ) : K))
    [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField = (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    {I : Type} [Finite I] [DecidableEq I] (base : I) (v : I → M.openBoundaryPlaces j)
    [∀ i : {k : I // k ≠ base}, Algebra (v i.val).val.toValuationSubring Ω]
    [∀ i : {k : I // k ≠ base}, IsScalarTower (v i.val).val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ i : {k : I // k ≠ base}, IsScalarTower K (v i.val).val.toValuationSubring Ω]
    (Q : ∀ i : {k : I // k ≠ base},
      Ideal (normalizationCommAlgCat (v i.val).val.toValuationSubring Ω))
    [∀ i, (Q i).IsMaximal] (a : {k : I // k ≠ base} → FiniteKummerH1 K X n) :
    let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    let : TopologicalSpace (rootsOfUnity (n : ℕ) K) := ⊥
    let x := Spec.algebraMap X.functionField Ω ≫ X.fromSpecStalk (genericPoint X)
    let C := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K))
    let χ (k : {k : I // k ≠ base}) : Aut (FiniteEtale.fiber x) →ₜ* rootsOfUnity (n : ℕ) K :=
      h1Character C x (a k)
    (∀ (i k : {l : I // l ≠ base}),
      finiteResidue M n j hj hn x (a k) (v i.val) = markedKummerContrast n base k i.val) →
    Function.Surjective (kummerProductCharacter χ) := by
  intro hnzero topology x C χ hResidue
  let J (i : {k : I // k ≠ base}) : Subgroup (Aut (FiniteEtale.fiber x)) :=
    genericPlaceInertia X (v i.val).val (Q i)
  refine kummerProductCharacter_surjective_of_inertiaAxes χ J ?_
  intro i
  exact markedKummerContrasts_actualInertia_axis M n j hj hn hfield base v i (Q i) a (hResidue i)

/-- Actual cohomological pullback and change of roots labels give the two
coordinate character evaluations in the same geometric fibre. -/
theorem kummerCharacter_pullback_roots_labels
    {S T : Scheme} [ConnectedSpace S] [ConnectedSpace T] (b : S ⟶ T)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ S)
    (C D : Type) [CommGroup C] [CommGroup D] [Finite C] [Finite D] (μ : C ≃* D) :
    let B := AddCommGrpCat.of (Additive C)
    let B' := AddCommGrpCat.of (Additive D)
    let α : B ⟶ B' := AddCommGrpCat.ofHom μ.toMonoidHom.toAdditive
    ∀ (a : Sheaf.H ((constantSheaf T.smallEtaleTopology AddCommGrpCat).obj B) 1)
      (g : Aut (FiniteEtale.fiber x)),
      μ (h1Character B (x ≫ b) a (FiniteEtale.fundamentalGroupHom b x g)) =
        h1Character B' x
          (Sheaf.H.map ((constantSheaf S.smallEtaleTopology AddCommGrpCat).map α) 1
            (constantCohomologyPullback b B 1 a)) g := by
  intro B B' α a g
  have h₁ := DFunLike.congr_fun (h1Character_schemePullback b B x a) g
  have h₂ := DFunLike.congr_fun
    (h1Character_naturality α x (constantCohomologyPullback b B 1 a)) g
  exact (congrArg μ h₁).trans h₂

/-- The degree of the original auxiliary cover is invertible when the
cardinality of its cyclic coefficient group is invertible. -/
theorem isUnit_natCard_aut_of_kummerProductLabels
    {R : Type*} [CommSemiring R] {X : Scheme} (W : FiniteEtale X)
    {I : Type} [Finite I] (C : Type) [Group C] [Finite C]
    (e : (Aut W)ᵐᵒᵖ ≃* (I → C)) (hC : IsUnit ((Nat.card C : ℕ) : R)) :
    IsUnit ((Nat.card (Aut W) : ℕ) : R) := by
  let : Fintype I := Fintype.ofFinite I
  have hcard : Nat.card (Aut W) = Nat.card (I → C) :=
    Nat.card_congr (MulOpposite.opEquiv.trans e.toEquiv)
  rw [hcard, Nat.card_pi, Finset.prod_const, Finset.card_univ, Nat.cast_pow]
  exact hC.pow _


end AnabelianGeometry.WeightFiltration
