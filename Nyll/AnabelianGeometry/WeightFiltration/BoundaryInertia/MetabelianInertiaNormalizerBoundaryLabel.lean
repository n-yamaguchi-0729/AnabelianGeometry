/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.GeometricProPBoundaryGaloisAction
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.MetabelianNormalizerAbelianAction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimaryBoundaryRangeComparison
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.CurveMetabelianBoundaryParameter

/-! # A metabelian inertia normalizer fixes the literal boundary label

For the aligned arithmetic marking, a normalizing element fixes the corresponding
actual geometric cusp under its Galois label. The boundary point action is the
one induced by geometric scalar base change.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC ProCGroups.Abelian
open AnabelianGeometry.GeometricFundamentalGroup NeronModelInfra
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance compactBoundaryLabelKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

variable
    (k K : Type) [Field k] [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra k K] [IsSepClosure k K]
    {C U : Scheme} [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) (i : U ⟶ C)


variable
    [IsIntegral (Limits.pullback (specMap k K) (i ≫ c))] [CompactSpace ↑(Limits.pullback (specMap
      k K) (i ≫ c))]
    {F : Type} [Field F] [Algebra K F]
    (M : CurveModel K F)
    (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase)
    (j : (Limits.pullback (specMap k K) (i ≫ c)) ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k K) = pullback.snd (specMap k K) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k K) (i ≫ c))
    [Algebra F (Limits.pullback (specMap k K) (i ≫ c)).functionField]
    (hfield : algebraMap F (Limits.pullback (specMap k K) (i ≫ c)).functionField =
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
      [Algebra F Ω]
    [IsScalarTower F (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
    [IsSepClosed Ω] [IsSepClosure (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
      [IsSepClosure F Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring F Ω]
    [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower K p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]

variable [IsCurveOver K F]

include eC heC hproj hbase hj hfield in
/-- The full arithmetic normalizer of the actual primary cusp inertia
intertwines its literal roots action and fixes the geometric cusp. -/
theorem metabelian_boundary_inertia_normalizer_root_action_of_alignedComparison
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j)) (ell : ℕ) [Fact ell.Prime] :
    let Y := pullback (specMap k K) (i ≫ c)
    let xi := Y.genericExtensionMorphism Ω
    ∀ (_hcoef : xi ≫ pullback.fst (specMap k K) (i ≫ c) = ξ K Ω)
      (hactualBase : (xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c) = ξ k Ω)
      (_halign : fieldFiberExtensionIso k K Ω ≪≫
        (eqToIso (congrArg fiber hactualBase)).symm =
          ((nonempty_fiber_iso
            ((xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c))
            (ξ k K)).some).symm),
    let q := arithmeticFundamentalGroupHom k K (i ≫ c)
      (xi ≫ pullback.snd (specMap k K) (i ≫ c))
    let r := arithmeticProPMetabelianProjection ell q
    let G := Aut (fiber xi)
    let μ := proPMetabelianMk ell G
    let E := geometricProPMetabelianKernelEquiv k K U (i ≫ c) xi ell
    let ι := r.toMonoidHom.ker.subtype.comp E.toMonoidHom
    ∀ (v : M.openBoundaryPlaces j) (γ : ArithmeticProPMetabelianQuotient ell q),
      let I := (genericPlaceInertia Y v.val (Q v)).map μ.toMonoidHom
      γ ∈ Subgroup.normalizer (I.map ι).carrier →
      let σ := r γ
      ∃ (θ : M.C ≅ M.C) (g : SemilinearAut K F),
        θ.hom ≫ eC.hom ≫ pullback.fst c (specMap k K) =
          eC.hom ≫ pullback.fst c (specMap k K) ∧
        θ.hom ≫ M.toBase = M.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
        SemilinearAut.baseAut g = σ.toRingEquiv ∧
        (∀ x y : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase,
          y.1 ≫ θ.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.1 →
            M.pointEquivPlace y = g • M.pointEquivPlace x) ∧
        g • v.val = v.val ∧
        ∀ t : (primeToRootsSystem K K).inverseLimit,
          geometricProPMetabelianConjugation k K U (i ≫ c) xi ell γ
              (μ (boundaryPlaceInertiaLift M j hj hfield Q v t)) =
            μ (boundaryPlaceInertiaLift M j hj hfield Q v
              (primeToRootsCoefficientMap K K σ.toRingHom t)) := by
  intro Y xi hcoef hactualBase halign q r G μ E ι v γ I hγ σ
  obtain ⟨θ, g, hθproj, hθbase, hgbase, hgpoint, hS, hσ⟩ :=
    boundary_geometric_proP_root_action_of_alignedComparison
      k K c i M eC heC j hj hproj hbase hfield Q ell hcoef hactualBase halign σ
  let P := G ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G
  let π : G →ₜ* P := ContinuousMonoidHom.quotientMk
    (proCResidualCore (FiniteGroupClass.pGroup ell) G)
  let ab := metabelianAbelianProjection P
  let β := (TopologicalAbelianization.mkₜ P).comp π
  let B := fun w : M.openBoundaryPlaces j =>
    (genericPlaceInertia Y w.val (Q w)).map β.toMonoidHom
  let ρ := (geometricProPAbelianGaloisAction k K U (i ≫ c) xi ell σ).toMonoidHom
  have hq := geometricProPAbelianGaloisAction_map_eq_of_normalizes k K U (i ≫ c) xi ell I γ hγ
  have hμ : ab.toMonoidHom.comp μ.toMonoidHom = β.toMonoidHom :=
    MonoidHom.ext (fun x => metabelianAbelianProjection_apply_mk P (π x))
  have hB : I.map ab.toMonoidHom = B v :=
    (Subgroup.map_map (genericPlaceInertia Y v.val (Q v)) ab.toMonoidHom μ.toMonoidHom).trans
      (congrArg (fun h => (genericPlaceInertia Y v.val (Q v)).map h) hμ)
  have hfixed : (B v).map ρ = B v :=
    (congrArg (fun J => J.map ρ) hB.symm).trans (hq.trans hB)
  have hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) π.toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation ell)
      (FiniteGroupClass.pGroup_hereditary ell)
  have hBinj : Function.Injective B :=
    genericPlaceInertia_proPAbelian_range_injective M j hj hfield Q ell π hπ hthree
  let w : M.openBoundaryPlaces j := ⟨g • v.val, (hS v.val).mp v.property⟩
  let b (s : M.openBoundaryPlaces j) := μ.comp (boundaryPlaceInertiaLift M j hj hfield Q s)
  have hb (s : M.openBoundaryPlaces j) : (b s).toMonoidHom.range =
      (genericPlaceInertia Y s.val (Q s)).map μ.toMonoidHom := by
    let f := (boundaryPlaceInertiaLift M j hj hfield Q s).toMonoidHom
    exact (MonoidHom.range_comp μ.toMonoidHom f).trans
      (congrArg (fun L => L.map μ.toMonoidHom) (boundaryPlaceInertiaLift_range M j hj hfield Q s))
  have hparam (s : M.openBoundaryPlaces j) (t : (primeToRootsSystem K K).inverseLimit) :
      ab (b s t) = TopologicalAbelianization.map π (boundaryPlaceInertiaHom M j hj hfield Q s t) :=
    metabelianAbelianProjection_apply_mk P (π (boundaryPlaceInertiaLift M j hj hfield Q s t))
  have hroot (t : (primeToRootsSystem K K).inverseLimit) :
      ρ (ab (b v t)) = ab (b w (primeToRootsCoefficientMap K K σ.toRingHom t)) := by
    rw [hparam, hparam]
    exact hσ v t
  have hmem (s : M.openBoundaryPlaces j) (z : TopologicalAbelianization P) :
      z ∈ B s ↔ ∃ t, ab (b s t) = z := by
    have he : ((genericPlaceInertia Y s.val (Q s)).map μ.toMonoidHom).map ab.toMonoidHom = B s :=
      (Subgroup.map_map _ _ _).trans
        (congrArg (fun f => (genericPlaceInertia Y s.val (Q s)).map f) hμ)
    rw [← he, ← hb s, ← MonoidHom.range_comp ab.toMonoidHom (b s).toMonoidHom]
    rfl
  have hregion : (B v).map ρ = B w := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨t, rfl⟩ := (hmem v a).mp ha
      exact (hmem w _).mpr ⟨_, (hroot t).symm⟩
    · intro hz
      obtain ⟨t, rfl⟩ := (hmem w z).mp hz
      obtain ⟨u, hu⟩ := (primeToRootsResidueEquiv K K σ.toRingEquiv).surjective t
      change primeToRootsCoefficientMap K K σ.toRingHom u = t at hu
      exact ⟨_, (hmem v _).mpr ⟨u, rfl⟩, (hroot u).trans (congrArg (fun s => ab (b w s)) hu)⟩
  have hv : w = v := hBinj (hregion.symm.trans hfixed)
  refine ⟨θ, g, hθproj, hθbase, hgbase, hgpoint, congrArg Subtype.val hv, ?_⟩
  intro t
  let conj := geometricProPMetabelianConjugation k K U (i ≫ c) xi ell γ
  have hbI : (b v).toMonoidHom.range = I := hb v
  have ht : b v t ∈ I := by
    rw [← hbI]
    exact ⟨t, rfl⟩
  have hconj : conj (b v t) ∈ I := by
    have hι : Function.Injective ι := Subtype.val_injective.comp E.injective
    apply (Subgroup.mem_map_iff_mem hι).mp
    rw [show ι (conj (b v t)) = γ * ι (b v t) * γ⁻¹ from
      geometricProPMetabelianConjugation_apply k K U (i ≫ c) xi ell γ (b v t)]
    exact ((Subgroup.mem_normalizer_iff.mp hγ) (ι (b v t))).mp ⟨b v t, ht, rfl⟩
  let t' := primeToRootsCoefficientMap K K σ.toRingHom t
  have hconjAb : ab (conj (b v t)) = ab (b v t') :=
    (geometricProPAbelianGaloisAction_projection k K U (i ≫ c) xi ell γ (b v t)).symm.trans
      ((hroot t).trans (congrArg (fun a => ab (b a t')) hv))
  rw [← hbI] at hconj
  obtain ⟨u, hu⟩ := hconj
  have : Finite (M.openBoundaryPlaces j) := M.openBoundaryPlaces_finite j
  have hn : Nontrivial (M.openBoundaryPlaces j) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨s, hs⟩ := exists_ne v
  let T := (primeToRootsSystem K K).inverseLimit
  let m := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) T)
  let β := (curveMetabelianBoundaryParameter M j hj hfield Q ell v).val
  have hβ (a : T) : β (m a) = b v a :=
    curveMetabelianBoundaryParameter_apply_mk M j hj hfield Q ell v a
  have he : m u = m (primeToRootsCoefficientMap K K σ.toRingHom t) := by
    apply curveMetabelianBoundaryParameter_abelian_injective M j hj hfield Q ell v s hs.symm
    change ab (β (m u)) = ab (β (m (primeToRootsCoefficientMap K K σ.toRingHom t)))
    rw [hβ, hβ]
    exact (congrArg ab hu).trans hconjAb
  change conj (b v t) = b v (primeToRootsCoefficientMap K K σ.toRingHom t)
  exact hu.symm.trans ((hβ u).symm.trans ((congrArg β he).trans (hβ _)))

include eC heC hproj hbase hj hfield in
/-- In the aligned arithmetic marking, a normalizer element's Galois
label fixes the actual geometric place, with the literal point-action formula. -/
theorem metabelian_boundary_inertia_normalizer_label_fixes_of_alignedComparison
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j)) (ell : ℕ) [Fact ell.Prime] :
    let Y := pullback (specMap k K) (i ≫ c)
    let xi := Y.genericExtensionMorphism Ω
    ∀ (_hcoef : xi ≫ pullback.fst (specMap k K) (i ≫ c) = ξ K Ω)
      (hactualBase : (xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c) = ξ k Ω)
      (_halign : fieldFiberExtensionIso k K Ω ≪≫
        (eqToIso (congrArg fiber hactualBase)).symm =
          ((nonempty_fiber_iso
            ((xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c))
            (ξ k K)).some).symm),
    let q := arithmeticFundamentalGroupHom k K (i ≫ c)
      (xi ≫ pullback.snd (specMap k K) (i ≫ c))
    let r := arithmeticProPMetabelianProjection ell q
    let G := Aut (fiber xi)
    let μ := proPMetabelianMk ell G
    let E := geometricProPMetabelianKernelEquiv k K U (i ≫ c) xi ell
    let ι := r.toMonoidHom.ker.subtype.comp E.toMonoidHom
    ∀ (v : M.openBoundaryPlaces j) (γ : ArithmeticProPMetabelianQuotient ell q),
      let I := (genericPlaceInertia Y v.val (Q v)).map μ.toMonoidHom
      γ ∈ Subgroup.normalizer (I.map ι).carrier →
      let σ := r γ
      ∃ (θ : M.C ≅ M.C) (g : SemilinearAut K F),
        θ.hom ≫ eC.hom ≫ pullback.fst c (specMap k K) =
          eC.hom ≫ pullback.fst c (specMap k K) ∧
        θ.hom ≫ M.toBase = M.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
        SemilinearAut.baseAut g = σ.toRingEquiv ∧
        (∀ x y : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase,
          y.1 ≫ θ.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.1 →
            M.pointEquivPlace y = g • M.pointEquivPlace x) ∧
        g • v.val = v.val := by
  intro Y xi hcoef hactualBase halign q r G μ E ι v γ I hγ σ
  obtain ⟨θ, g, hθproj, hθbase, hgbase, hgpoint, hv, _⟩ :=
    metabelian_boundary_inertia_normalizer_root_action_of_alignedComparison
      k K c i M eC heC j hj hproj hbase hfield Q hthree ell hcoef hactualBase halign v γ hγ
  exact ⟨θ, g, hθproj, hθbase, hgbase, hgpoint, hv⟩

end AnabelianGeometry.WeightFiltration
