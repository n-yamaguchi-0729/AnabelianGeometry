/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.KummerAuxiliaryFibreFamily

/-! # An auxiliary Galois cover from the relative contrast classes -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Cohomology EtaleFundamentalGroups.Inertia
open SchemeTheory

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- A family of relative Kummer classes with the actual contrast residues
produces one pointed relative Galois cover, of invertible degree.
Its pullbacks realize the literal contrast characters on both geometric fibres. -/
theorem exists_pointedKummerAuxiliary_of_markedResidueClasses
    {R : Type} [CommRing R] (n : ℕ+) (hnR : IsUnit ((n : ℕ) : R))
    [Finite (rootsOfUnity (n : ℕ) R)]
    {I : Type} [Finite I] [DecidableEq I] (i₀ : I)
    {U : Scheme} [ConnectedSpace U]
    (K F Ω : Bool → Type) [∀ b, Field (K b)] [∀ b, IsAlgClosed (K b)]
    [∀ b, Field (F b)] [∀ b, Algebra (K b) (F b)] [∀ b, Field (Ω b)]
    [∀ b, IsSepClosed (Ω b)]
    (M : ∀ b, CurveModel (K b) (F b)) (X : Bool → Scheme)
    [∀ b, IsIntegral (X b)] [∀ b, CompactSpace (X b)]
    (j : ∀ b, X b ⟶ (M b).C) [∀ b, IsOpenImmersion (j b)] (hj : ∀ b, DenseRange (j b))
    [∀ b, Algebra (F b) (X b).functionField]
    (hfield : ∀ b, algebraMap (F b) (X b).functionField =
      ((j b).functionFieldMap (hj b)).comp (M b).ffEquiv.toRingHom)
    [∀ b, Algebra (X b).functionField (Ω b)] [∀ b, Algebra (F b) (Ω b)]
    [∀ b, IsScalarTower (F b) (X b).functionField (Ω b)]
    [∀ b, IsSepClosure (X b).functionField (Ω b)] [∀ b, IsSepClosure (F b) (Ω b)]
    (v : ∀ b, I → (M b).openBoundaryPlaces (j b))
    [∀ b (i : {i : I // i ≠ i₀}), Algebra (v b i.val).val.toValuationSubring (Ω b)]
    [∀ b (i : {i : I // i ≠ i₀}), IsScalarTower (v b i.val).val.toValuationSubring (F b) (Ω b)]
    [∀ b, Algebra (K b) (Ω b)]
    [∀ b (i : {i : I // i ≠ i₀}), IsScalarTower (K b) (v b i.val).val.toValuationSubring (Ω b)]
    (Q : ∀ b (i : {i : I // i ≠ i₀}),
      Ideal (normalizationCommAlgCat (v b i.val).val.toValuationSubring (Ω b)))
    [∀ b i, (Q b i).IsMaximal]
    (e : ∀ b, R →+* K b) (μ : ∀ b, rootsOfUnity (n : ℕ) R ≃* rootsOfUnity (n : ℕ) (K b))
    (g : ∀ b, X b ⟶ U) :
    let J := {i : I // i ≠ i₀}
    let A := rootsOfUnity (n : ℕ) R
    let B (b : Bool) : Type := rootsOfUnity (n : ℕ) (K b)
    let : TopologicalSpace A := ⊥
    let : ∀ b, TopologicalSpace (B b) := fun _ ↦ ⊥
    let x (b : Bool) := Spec.algebraMap (X b).functionField (Ω b) ≫
      (X b).fromSpecStalk (genericPoint (X b))
    let C := AddCommGrpCat.of (Additive A)
    let C' (b : Bool) := AddCommGrpCat.of (Additive (B b))
    let α (b : Bool) : C ⟶ C' b := AddCommGrpCat.ofHom (μ b).toMonoidHom.toAdditive
    let pullClass (b : Bool) (a : Sheaf.H
        ((constantSheaf U.smallEtaleTopology AddCommGrpCat).obj C) 1) :
        FiniteKummerH1 (K b) (X b) n :=
      Sheaf.H.map ((constantSheaf (X b).smallEtaleTopology AddCommGrpCat).map (α b)) 1
        (constantCohomologyPullback (g b) C 1 a)
    let hn (b : Bool) : IsUnit ((n : ℕ) : K b) :=
      map_natCast (e b) (n : ℕ) ▸ hnR.map (e b)
    ∀ (path : ∀ b, FiniteEtale.fiber (x b ≫ g b) ≅ FiniteEtale.fiber (x false ≫ g false))
      (a : J → Sheaf.H ((constantSheaf U.smallEtaleTopology AddCommGrpCat).obj C) 1),
      (∀ b (k : J) (i : I),
        finiteResidue (M b) n (j b) (hj b) (hn b) (x b) (pullClass b (a k)) (v b i) =
          markedKummerContrast (n : ℕ) i₀ k i) →
      ∃ (V : FiniteEtale U) (hV : IsGalois V)
        (v₀ : (FiniteEtale.fiber (x false ≫ g false)).obj V)
        (eV : (Aut V)ᵐᵒᵖ ≃* (J → A)),
        IsUnit ((Nat.card (Aut V) : ℕ) : R) ∧
        eV.toMonoidHom.comp
          (finiteEtaleGaloisCoverQuotientMonoidHom (x false ≫ g false) V hV v₀) =
            (kummerProductCharacter fun k ↦
              h1Character C (x false ≫ g false) (a k)).toMonoidHom ∧
        ∀ b, ∃ (W : FiniteEtale (X b)) (hW : IsGalois W)
          (w : (FiniteEtale.fiber (x b)).obj W) (eW : (Aut W)ᵐᵒᵖ ≃* (J → B b)),
          eW.toMonoidHom.comp (finiteEtaleGaloisCoverQuotientMonoidHom (x b) W hW w) =
            (kummerProductCharacter fun k ↦
              h1Character (C' b) (x b) (pullClass b (a k))).toMonoidHom ∧
          ∃ f : W ≅ (FiniteEtale.pullback (g b)).obj V,
            FiniteEtale.pointedPullbackFiberEquiv (g b) (x b) (x b ≫ g b) rfl V
              ((FiniteEtale.fiber (x b)).map f.hom w) = (path b).inv.app V v₀ := by
  intro J A B tA tB x C C' α pullClass hn path a hResidue
  let dA : @DiscreteTopology A ⊥ := ⟨rfl⟩
  let dB : ∀ b, @DiscreteTopology (B b) ⊥ := fun _ ↦ ⟨rfl⟩
  let χ (k : J) := h1Character C (x false ≫ g false) (a k)
  let ψ (b : Bool) (k : J) := h1Character (C' b) (x b) (pullClass b (a k))
  have hSurj (b : Bool) : Function.Surjective (kummerProductCharacter (ψ b)) :=
    markedKummerContrasts_joint_surjective (M b) n (j b) (hj b) (hn b) (hfield b)
      i₀ (v b) (Q b) (pullClass b ∘ a) (fun i k ↦ hResidue b k i.val)
  have hCompare b k σ : μ b (χ k ((path b).conjAut
      (FiniteEtale.fundamentalGroupHom (g b) (x b) σ))) = ψ b k σ :=
    kummerCharacter_pullback_roots_labels_of_path (g b) (x b) (x false ≫ g false)
      (path b) A (B b) (μ b) (a k) σ
  have hAux := @exists_pointedKummerAuxiliary_of_compatibleProducts
    Bool false U inferInstance (Ω false) inferInstance inferInstance (x false ≫ g false)
    X (fun b ↦ inferInstanceAs (ConnectedSpace (X b))) g Ω _ _ x path
    J inferInstance A inferInstance inferInstance ⊥ dA
    B (fun b ↦ inferInstanceAs (Group (B b))) (fun b ↦ inferInstanceAs (Finite (B b)))
    (fun _ ↦ ⊥) dB μ χ ψ hSurj hCompare
  obtain ⟨V, hV, v₀, eV, hLabel, hFibre⟩ := hAux
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have : NeZero ((n : ℕ) : K false) := ⟨(hn false).ne_zero⟩
  have hCard : Nat.card A = n :=
    (Nat.card_congr (μ false).toEquiv).trans
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (K false) n)
  have hUnit : IsUnit ((Nat.card A : ℕ) : R) := by
    simpa only [hCard] using hnR
  exact ⟨V, hV, v₀, eV, isUnit_natCard_aut_of_kummerProductLabels V A eV hUnit, hLabel, hFibre⟩

end AnabelianGeometry.WeightFiltration
