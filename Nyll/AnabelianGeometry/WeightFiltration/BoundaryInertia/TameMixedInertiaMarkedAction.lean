module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.AlignedBoundaryGeometricGaloisAction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaGaloisAction

/-! # Original arithmetic labels on the Galois action on boundary inertia -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

open NeronModelInfra

/-- For an aligned geometric point, the original inertia images are
permuted by the literal element of the marked absolute Galois group.
This statement applies in arbitrary characteristic. -/
theorem boundaryInertia_abelianImage_galois_of_alignedComparison
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K] [IsAlgClosed K]
    {C U : Scheme} [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) (i : U ⟶ C)
    [IsIntegral (constantBaseChange k K (i ≫ c))]
    [ConnectedSpace (constantBaseChange k K (i ≫ c))]
    [Algebra K (constantBaseChangeField k K (i ≫ c))]
    (M : CurveModel K (constantBaseChangeField k K (i ≫ c)))
    (eC : M.C ≅ pullback c (Spec.algebraMap k K))
    (heC : eC.hom ≫ pullback.snd c (Spec.algebraMap k K) = M.toBase)
    (j : constantBaseChange k K (i ≫ c) ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (Spec.algebraMap k K) =
      pullback.snd (Spec.algebraMap k K) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (Spec.algebraMap k K) (i ≫ c))
    (hfield : ∀ z : constantBaseChangeField k K (i ≫ c),
      j.denseFieldMap hj (M.ffEquiv z) = z)
    {Ω : Type} [Field Ω] [Algebra (constantBaseChangeField k K (i ≫ c)) Ω]
    [IsSepClosed Ω] [IsSepClosure (constantBaseChangeField k K (i ≫ c)) Ω]
    [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces j,
      IsScalarTower v.val.toValuationSubring (constantBaseChangeField k K (i ≫ c)) Ω]
    (Q : ∀ v : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal] :
    let f := i ≫ c
    let X := constantBaseChange k K f
    let xi := X.genericExtensionMorphism Ω
    let p := pullback.snd (Spec.algebraMap k K) f
    ∀ (_hcoef : xi ≫ pullback.fst (Spec.algebraMap k K) f = ξ K Ω)
      (hactual : (xi ≫ p) ≫ f = ξ k Ω)
      (_halign : fieldFiberExtensionIso k K Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
        ((nonempty_fiber_iso ((xi ≫ p) ≫ f) (ξ k K)).some).symm)
      (σ : Gal(K/k)),
      ∃ (θ : M.C ≅ M.C) (g : SemilinearAut K X.functionField),
        θ.hom ≫ eC.hom ≫ pullback.fst c (Spec.algebraMap k K) =
          eC.hom ≫ pullback.fst c (Spec.algebraMap k K) ∧
        θ.hom ≫ M.toBase = M.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
        SemilinearAut.baseAut g = σ.toRingEquiv ∧
        (∀ x y : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase,
          y.val ≫ θ.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.val →
            M.pointEquivPlace y = g • M.pointEquivPlace x) ∧
        ∃ hS : ∀ v : Place K X.functionField,
          v ∈ M.openBoundaryPlaces j ↔ g • v ∈ M.openBoundaryPlaces j,
        ∀ v : M.openBoundaryPlaces j,
          let b := TopologicalAbelianization.mk (Aut (fiber xi))
          let w : M.openBoundaryPlaces j := ⟨g • v.val, (hS v.val).mp v.property⟩
          ((genericPlaceInertia X v.val (Q v)).map b).map
            (geometricAbelianGaloisAction k K U f xi σ).toMonoidHom =
              (genericPlaceInertia X w.val (Q w)).map b := by
  intro f X xi p hcoef hactual halign σ
  let θX := coefficientBaseChangeIso k K f σ
  obtain ⟨θ, g, hθproj, hθbase, hgbase, hgfun, hgpoint⟩ :=
    M.exists_baseChange_semilinear_action c eC heC σ
  have hsquare : θX.hom ≫ j = j ≫ θ.hom := by
    apply (cancel_mono eC.hom).1
    apply pullback.hom_ext
    · simp only [Category.assoc]
      rw [hproj, ← Category.assoc θX.hom (pullback.snd (Spec.algebraMap k K) (i ≫ c)) i,
        coefficientBaseChangeIso_hom_snd, hθproj, hproj]
    · simp only [Category.assoc, heC]
      rw [hbase, coefficientBaseChangeIso_hom_fst, hθbase,
        ← Category.assoc j M.toBase (Spec.map (CommRingCat.ofHom σ.toRingHom)), hbase]
  obtain ⟨hS, hφ⟩ := M.openBoundary_semilinear_compatibility j hj θX θ
    σ.toRingEquiv g hθbase hsquare hgpoint (M.functionFieldRingEquiv_semilinear θ g hgfun)
  obtain ⟨a, ha, hpoint, hlabel⟩ :=
    genericCoefficient_sourceAction_of_alignedComparison
      k K U f Ω xi rfl hcoef hactual halign σ
  have ha' (z : X.functionField) :
      a (algebraMap X.functionField Ω z) =
        algebraMap X.functionField Ω (SemilinearAut.toRingAut g z) := by
    have hz := hφ z
    rw [hfield z, hfield (SemilinearAut.toRingAut g z)] at hz
    exact (ha z).trans (congrArg (algebraMap X.functionField Ω) hz)
  have hsource : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (xi ≫ p) = xi ≫ p := by
    rw [← Category.assoc, hpoint, Category.assoc, coefficientBaseChangeIso_hom_snd]
  refine ⟨θ, g, hθproj, hθbase, hgbase, hgpoint, hS, ?_⟩
  intro v
  have h := boundaryInertia_abelianImage_source_semilinear k K U f M j Q
    g hS a ha' hsource v
  dsimp only at hlabel h
  rw [hlabel] at h
  exact h

end AnabelianGeometry.WeightFiltration
