/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Rational.InstIsCurveOverRatFunc
public import Nyll.AlgebraicCurves.Models.Ramification.BoundaryNormalizationPrimes
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.GeometricModelInertiaNaturality
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.MarkedMetabelianKernelNaturality
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.GeometricOuterAbelianAction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.MetabelianBoundaryFixing
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.MetabelianOuterSchemeIsoComposition
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimaryBoundaryRangeComparison
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaClosedAbelian
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence

/-!
# The natural metabelian outer map detects a genus-zero curve automorphism

The geometric primary abelian action suffices to recover the permutation
of cusps. The same marked comparison moves the range of each cusp to that
of its image under the original automorphism.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance compactInjectivityArithmeticKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

private theorem geometricAbelianAction_on_projected_representative
    {G A Γ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Group Γ]
    (r : A →* Γ) (E : MaxSolvQuot G 2 ≃ₜ* r.ker) (Φ : OverQuotientEquiv r r)
    {z w : MaxSolvQuot G 2}
    (h : E w = kernelContinuousMulEquiv Φ.val r r Φ.property (E z)) :
    let ab := (metabelianAbelianizationEquiv G).trans (TopologicalAbelianization.congr E)
    ab (metabelianAbelianProjection G w) = Φ.geometricAbelianAction
      (ab (metabelianAbelianProjection G z)) := by
  intro ab
  change (TopologicalAbelianization.congr E)
      (metabelianAbelianizationEquiv G (metabelianAbelianProjection G w)) =
    Φ.geometricAbelianAction ((TopologicalAbelianization.congr E)
      (metabelianAbelianizationEquiv G (metabelianAbelianProjection G z)))
  rw [metabelianAbelianizationEquiv_projection, metabelianAbelianizationEquiv_projection,
    TopologicalAbelianization.congr_apply_mk, TopologicalAbelianization.congr_apply_mk, h]
  exact (TopologicalAbelianization.congr_apply_mk
    (kernelContinuousMulEquiv Φ.val r r Φ.property) (E z)).symm

private theorem subgroup_image_eq_of_preserved_closed_subgroup
    {G B A : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [Group B] [TopologicalSpace B] [Group A] [TopologicalSpace A] [T2Space A]
    (π : G →ₜ* B) (e : B ≃ₜ* A) (d : G →* G) (S : A ≃ₜ* A)
    (hmap : ∀ z, e (π (d z)) = S (e (π z)))
    (I J : Subgroup G) (hI : IsClosed (I : Set G))
    (hIJ : (I.map d).map π.toMonoidHom = J.map π.toMonoidHom)
    (hpreserve : ∀ H : Subgroup A, IsClosed (H : Set A) → H.map S.toMonoidHom = H) :
    I.map π.toMonoidHom = J.map π.toMonoidHom := by
  let f := (ContinuousMonoidHom.toContinuousMonoidHom e).comp π
  have hc : IsClosed (I.map f.toMonoidHom : Set A) :=
    (hI.isCompact.image f.continuous).isClosed
  have hcomp : f.toMonoidHom.comp d = S.toMonoidHom.comp f.toMonoidHom := MonoidHom.ext hmap
  apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
  calc
    _ = I.map f.toMonoidHom := Subgroup.map_map _ _ _
    _ = (I.map f.toMonoidHom).map S.toMonoidHom := (hpreserve _ hc).symm
    _ = I.map (f.toMonoidHom.comp d) :=
        (Subgroup.map_map _ _ _).trans (congrArg I.map hcomp.symm)
    _ = ((I.map d).map π.toMonoidHom).map e.toMonoidHom := by
      rw [Subgroup.map_map, Subgroup.map_map, MonoidHom.comp_assoc]
      rfl
    _ = _ := congrArg (fun H => H.map e.toMonoidHom) hIJ

private theorem abelianAction_trans_congr
    {P Q R Γ : Type*} [Group P] [Group Q] [Group R] [Group Γ]
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
    [IsTopologicalGroup P] [IsTopologicalGroup Q] [IsTopologicalGroup R]
    {p : P →* Γ} {q : Q →* Γ} {r : R →* Γ}
    {a b : OuterEquiv p q} {c d : OuterEquiv q r}
    (hab : a.geometricAbelianAction = b.geometricAbelianAction)
    (hcd : c.geometricAbelianAction = d.geometricAbelianAction) :
    (a.trans c).geometricAbelianAction = (b.trans d).geometricAbelianAction := by
  rw [OuterEquiv.geometricAbelianAction_trans, OuterEquiv.geometricAbelianAction_trans, hab, hcd]

section Scheme

variable (k : Type) [Field k] [CharZero k] [Field.FG k]
variable {X : Scheme} [ConnectedSpace X] [CompactSpace X] [QuasiSeparatedSpace X]
variable (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]

local notation "U[" k "," f "]" =>
  (Limits.pullback (specMap k (AlgebraicClosure k)) f : Scheme)

variable [IsIntegral U[k,f]] [CompactSpace U[k,f]]
variable (M : CurveModel (AlgebraicClosure k) (RatFunc (AlgebraicClosure k)))
variable (j : U[k,f] ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hbase : j ≫ M.toBase = Limits.pullback.fst (specMap k (AlgebraicClosure k)) f)
    [Algebra (RatFunc (AlgebraicClosure k)) U[k,f].functionField]
    (hfield : algebraMap (RatFunc (AlgebraicClosure k)) U[k,f].functionField =
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    [Algebra U[k,f].functionField Ω] [Algebra (RatFunc (AlgebraicClosure k)) Ω]
    [Algebra (AlgebraicClosure k) Ω]
    [IsScalarTower (RatFunc (AlgebraicClosure k)) U[k,f].functionField Ω]
    [IsSepClosure U[k,f].functionField Ω] [IsSepClosure (RatFunc (AlgebraicClosure k)) Ω]
    [placeAlgebra : ∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
    [placeTower : ∀ v : M.openBoundaryPlaces j,
      IsScalarTower v.val.toValuationSubring (RatFunc (AlgebraicClosure k)) Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower (AlgebraicClosure k) v.val.toValuationSubring Ω]
    (Q : ∀ v : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal]

include hj hbase hfield Q in
/-- A genus-zero automorphism preserving every closed subgroup of the
geometric pro-`p` abelianization fixes each cusp and is the identity. -/
theorem schemeIso_eq_refl_of_proPMetabelianAbelianAction_preserves_closed_subgroups
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (I : X ≅ X) (hI : I.hom ≫ f = f) (p : ℕ) [Fact p.Prime] :
    let xi := U[k,f].genericExtensionMorphism Ω
    let x := xi ≫ Limits.pullback.snd (specMap k (AlgebraicClosure k)) f
    let q := arithmeticFundamentalGroupHom k (AlgebraicClosure k) f x
    let A := TopologicalAbelianization (arithmeticProPMetabelianProjection p q).toMonoidHom.ker
    let S := (proPMetabelianOuterOfSchemeIso k f f I hI x x p).geometricAbelianAction
    (∀ H : Subgroup A, IsClosed (H : Set A) → H.map S.toMonoidHom = H) →
      I = Iso.refl X := by
  intro xi x q A S hAction
  let a := specMap k (AlgebraicClosure k)
  let J := coefficientBaseChangeSchemeIso a f f I hI
  have hJ : J.hom ≫ j ≫ M.toBase = j ≫ M.toBase := by
    rw [hbase]
    exact coefficientBaseChangeSchemeIso_fst a f f I hI
  apply schemeIso_eq_refl_of_coefficientBaseChangeSchemeIso_eq_refl (K := AlgebraicClosure k) f I hI
  apply openCurveIso_eq_refl_of_boundary_place_equiv M j J hJ hthree
  intro C hC hcomm v
  obtain ⟨t, ht⟩ := @exists_modelIso_boundaryInertia_fiber_transport
    _ _ _ _ _ _ _ M _ _ j _ hj _ hfield _ _ _ _ _ _ placeAlgebra placeTower Q _ C hC J hcomm
  obtain ⟨e, ⟨tₐ, htₐ⟩, hSquare⟩ :=
    exists_schemeIso_marked_geometric_comparison k (AlgebraicClosure k) f f I hI xi xi rfl t
  let d := FullOuterEquiv.schemeIsoGroupEquiv xi xi J (pullbackFiberIso J.hom xi ≪≫ t)
  have hd (z : Aut (fiber xi)) :
      d z = continuousConjAut t (fundamentalGroupHom J.hom xi z) := by
    rw [FullOuterEquiv.schemeIsoGroupEquiv_apply]
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  let Φ := e.proPMetabelian p q q
  let r := (arithmeticProPMetabelianProjection p q).toMonoidHom
  have hClass : proPMetabelianOuterOfSchemeIso k f f I hI x x p = OuterEquiv.mk Φ :=
    proPMetabelianOuterOfSchemeIso_eq_mk k f f I hI x x p (inferInstance : Field.FG k) e tₐ htₐ
  let G := Aut (fiber xi)
  let R := proCResidualCore (FiniteGroupClass.pGroup p) G
  let P := G ⧸ R
  let π : G →ₜ* P := ContinuousMonoidHom.quotientMk R
  let qAb := ((TopologicalAbelianization.mkₜ P).comp π).toMonoidHom
  let E := geometricProPMetabelianKernelEquiv k (AlgebraicClosure k) X f xi p
  let F := kernelContinuousMulEquiv Φ.val r r Φ.property
  have hGeom (z : G) :
      E (proPMetabelianMk p G (d z)) = F (E (proPMetabelianMk p G z)) := by
    apply Subtype.ext
    exact (markedMetabelianKernel_mk_natural k (AlgebraicClosure k) X X f f xi xi p e d
      (fun w => (hSquare w).trans (congrArg (fundamentalGroupHom
        (Limits.pullback.snd (specMap k (AlgebraicClosure k)) f) xi) (hd w).symm)) z).symm
  let ab := (metabelianAbelianizationEquiv P).trans (TopologicalAbelianization.congr E)
  have hS : S = Φ.geometricAbelianAction := congrArg OuterEquiv.geometricAbelianAction hClass
  have hAb (z : G) : ab (qAb (d z)) = S (ab (qAb z)) :=
    (geometricAbelianAction_on_projected_representative r E Φ (hGeom z)).trans
      (DFunLike.congr_fun hS (ab (qAb z))).symm
  let w := boundaryPlaceEquivOfModelIso M M j j C J hcomm v
  let dMap : G →* G :=
    (continuousConjAut t).toMonoidHom.comp (fundamentalGroupHom J.hom xi).toMonoidHom
  let IV : Subgroup G := genericPlaceInertia U[k,f] v.val (Q v)
  let IW : Subgroup G := genericPlaceInertia U[k,f] w.val (Q w)
  have hRange : (IV.map dMap).map qAb = IW.map qAb := ht qAb v
  have himages : IV.map qAb = IW.map qAb :=
    subgroup_image_eq_of_preserved_closed_subgroup ((TopologicalAbelianization.mkₜ P).comp π)
      ab dMap S (fun z => (congrArg (fun x => ab (qAb x)) (hd z).symm).trans (hAb z))
      IV IW (boundaryInertia_isClosed M j hj hfield Q v) hRange hAction
  have hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation p)
      (FiniteGroupClass.pGroup_hereditary p)
  let : IsCurveOver (AlgebraicClosure k) (RatFunc (AlgebraicClosure k)) :=
    AlgebraicCurve.instIsCurveOverRatFunc (AlgebraicClosure k)
  exact (genericPlaceInertia_proPAbelian_range_injective
    M j hj hfield Q p π hπ hthree himages).symm

include hj hbase hfield Q in
/-- A genus-zero automorphism acting trivially on the geometric pro-`p`
abelianization at the original generic point is the identity. -/
theorem schemeIso_eq_refl_of_proPMetabelianAbelianAction_eq_refl
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (I : X ≅ X) (hI : I.hom ≫ f = f) (p : ℕ) [Fact p.Prime] :
    let xi := U[k,f].genericExtensionMorphism Ω
    let x := xi ≫ Limits.pullback.snd (specMap k (AlgebraicClosure k)) f
    let q := arithmeticFundamentalGroupHom k (AlgebraicClosure k) f x
    (proPMetabelianOuterOfSchemeIso k f f I hI x x p).geometricAbelianAction =
      ContinuousMulEquiv.refl
        (TopologicalAbelianization (arithmeticProPMetabelianProjection p q).toMonoidHom.ker) →
      I = Iso.refl X := by
  intro xi x q hAction
  let A := TopologicalAbelianization (arithmeticProPMetabelianProjection p q).toMonoidHom.ker
  let S : A ≃ₜ* A := (proPMetabelianOuterOfSchemeIso k f f I hI x x p).geometricAbelianAction
  have hp (H : Subgroup A) (_ : IsClosed (H : Set A)) : H.map S.toMonoidHom = H :=
    (congrArg (fun e : A ≃ₜ* A => H.map e.toMonoidHom) hAction).trans (Subgroup.map_id H)
  exact schemeIso_eq_refl_of_proPMetabelianAbelianAction_preserves_closed_subgroups
    k f M j hj hbase hfield Q hthree I hI p hp

include hj hbase hfield Q in
/-- The identity geometric outer class forces the original curve automorphism
to be the identity. -/
theorem schemeIso_eq_refl_of_proPMetabelianOuter_eq_refl
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (I : X ≅ X) (hI : I.hom ≫ f = f) (p : ℕ) [Fact p.Prime] :
    let xi := U[k,f].genericExtensionMorphism Ω
    let x := xi ≫ Limits.pullback.snd (specMap k (AlgebraicClosure k)) f
    let q := arithmeticFundamentalGroupHom k (AlgebraicClosure k) f x
    proPMetabelianOuterOfSchemeIso k f f I hI x x p =
      OuterEquiv.refl (arithmeticProPMetabelianProjection p q).toMonoidHom →
      I = Iso.refl X := by
  intro xi x q h
  exact schemeIso_eq_refl_of_proPMetabelianAbelianAction_eq_refl k f M j hj hbase hfield Q
    hthree I hI p ((congrArg OuterEquiv.geometricAbelianAction h).trans
      OuterEquiv.geometricAbelianAction_refl)

include hj hbase hfield Q in
/-- Curve isomorphisms are distinguished by the geometric pro-`p` abelian
actions at arbitrary arithmetic geometric base points. -/
theorem proPMetabelianAbelianActionOfSchemeIso_injective
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    {Y : Scheme} [ConnectedSpace Y] (g : Y ⟶ Spec (.of k)) [GeometricallyConnected g]
    {Λ Λ' : Type} [Field Λ] [Field Λ'] [IsSepClosed Λ] [IsSepClosed Λ']
    (x : Spec (.of Λ) ⟶ X) (y : Spec (.of Λ') ⟶ Y) (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun I : {I : X ≅ Y // I.hom ≫ g = f} =>
      (proPMetabelianOuterOfSchemeIso k f g I.val I.property x y p).geometricAbelianAction) := by
  intro I J h
  let x₀ := U[k,f].genericExtensionMorphism Ω ≫
    Limits.pullback.snd (specMap k (AlgebraicClosure k)) f
  have hfg : Field.FG k := inferInstance
  have hID : (Iso.refl X).hom ≫ f = f := Category.id_comp f
  have hAtGeneric (D : {D : X ≅ Y // D.hom ≫ g = f}) :
      proPMetabelianOuterOfSchemeIso k f g D.val D.property x₀ y p =
        OuterEquiv.trans (proPMetabelianOuterOfSchemeIso k f f (Iso.refl X) hID x₀ x p)
          (proPMetabelianOuterOfSchemeIso k f g D.val D.property x y p) := by
    have hh : ((Iso.refl X) ≪≫ D.val).hom ≫ g = f := by
      rw [Iso.refl_trans, D.property]
    have hcomp := proPMetabelianOuterOfSchemeIso_trans k f f (Iso.refl X) hID x₀ x p
      g D.val D.property y hfg
    have hmaps (A B : X ≅ Y) (hA : A.hom ≫ g = f) (hB : B.hom ≫ g = f) (h : A = B) :
        proPMetabelianOuterOfSchemeIso k f g A hA x₀ y p =
          proPMetabelianOuterOfSchemeIso k f g B hB x₀ y p := by
      subst B
      rfl
    exact (hmaps _ _ hh D.property (Iso.refl_trans D.val)).symm.trans hcomp
  have hGeneric :
      (proPMetabelianOuterOfSchemeIso k f g I.val I.property x₀ y p).geometricAbelianAction =
        (proPMetabelianOuterOfSchemeIso k f g J.val J.property x₀ y p).geometricAbelianAction := by
    let e₀ := proPMetabelianOuterOfSchemeIso k f f (Iso.refl X) hID x₀ x p
    have htrans := abelianAction_trans_congr
      (a := e₀) (b := e₀) rfl h
    exact (congrArg OuterEquiv.geometricAbelianAction (hAtGeneric I)).trans
      (htrans.trans (congrArg OuterEquiv.geometricAbelianAction (hAtGeneric J)).symm)
  have hInv : J.val.inv ≫ f = g :=
    (congrArg (fun a : X ⟶ Spec (.of k) => J.val.inv ≫ a) J.property.symm).trans
      (J.val.inv_hom_id_assoc g)
  have hDiff : (I.val ≪≫ J.val.symm).hom ≫ f = f := by
    rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, hInv, I.property]
  have hDiffJ : (J.val ≪≫ J.val.symm).hom ≫ f = f := by rw [Iso.self_symm_id, hID]
  have hSame :
      OuterEquiv.geometricAbelianAction
          (proPMetabelianOuterOfSchemeIso k f f (I.val ≪≫ J.val.symm) hDiff x₀ x₀ p) =
        OuterEquiv.geometricAbelianAction
          (proPMetabelianOuterOfSchemeIso k f f (J.val ≪≫ J.val.symm) hDiffJ x₀ x₀ p) := by
    let eInv := proPMetabelianOuterOfSchemeIso k g f J.val.symm hInv y x₀ p
    have htrans := abelianAction_trans_congr (c := eInv) (d := eInv) hGeneric rfl
    have hI := proPMetabelianOuterOfSchemeIso_trans
      k f g I.val I.property x₀ y p f J.val.symm hInv x₀ hfg
    have hJ := proPMetabelianOuterOfSchemeIso_trans
      k f g J.val J.property x₀ y p f J.val.symm hInv x₀ hfg
    exact (congrArg OuterEquiv.geometricAbelianAction hI).trans
      (htrans.trans (congrArg OuterEquiv.geometricAbelianAction hJ).symm)
  have hId : proPMetabelianOuterOfSchemeIso k f f (J.val ≪≫ J.val.symm) hDiffJ x₀ x₀ p =
      proPMetabelianOuterOfSchemeIso k f f (Iso.refl X) hID x₀ x₀ p := by
    have hmaps (A : X ≅ X) (hA : A.hom ≫ f = f) (h : A = Iso.refl X) :
        proPMetabelianOuterOfSchemeIso k f f A hA x₀ x₀ p =
          proPMetabelianOuterOfSchemeIso k f f (Iso.refl X) hID x₀ x₀ p := by
      subst A
      rfl
    exact hmaps _ _ J.val.self_symm_id
  have hRefl := proPMetabelianOuterOfSchemeIso_refl k f x₀ p hfg
  have hI := schemeIso_eq_refl_of_proPMetabelianAbelianAction_eq_refl
    k f M j hj hbase hfield Q hthree (I.val ≪≫ J.val.symm) hDiff p
    (hSame.trans ((congrArg OuterEquiv.geometricAbelianAction (hId.trans hRefl)).trans
      OuterEquiv.geometricAbelianAction_refl))
  apply Subtype.ext
  have hCancel := congrArg (fun B : X ≅ X => B ≪≫ J.val) hI
  simpa only [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl, Iso.refl_trans] using hCancel

include hj hbase hfield Q in
/-- The natural metabelian outer map is injective at arbitrary arithmetic
geometric base points. -/
theorem proPMetabelianOuterOfSchemeIso_injective
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    {Y : Scheme} [ConnectedSpace Y] (g : Y ⟶ Spec (.of k)) [GeometricallyConnected g]
    {Λ Λ' : Type} [Field Λ] [Field Λ'] [IsSepClosed Λ] [IsSepClosed Λ']
    (x : Spec (.of Λ) ⟶ X) (y : Spec (.of Λ') ⟶ Y) (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun I : {I : X ≅ Y // I.hom ≫ g = f} =>
      proPMetabelianOuterOfSchemeIso k f g I.val I.property x y p) := by
  intro I J h
  exact proPMetabelianAbelianActionOfSchemeIso_injective
    k f M j hj hbase hfield Q hthree g x y p
    (congrArg OuterEquiv.geometricAbelianAction h)

end Scheme

section CanonicalChart

attribute [local instance] placeBaseAmbientAlgebra placeBaseAmbientTower

variable (k : Type) [Field k] [CharZero k] [Field.FG k]
    {X Y : Scheme} [ConnectedSpace X] [CompactSpace X] [QuasiSeparatedSpace X]
    [ConnectedSpace Y]
    (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]
    (g : Y ⟶ Spec (.of k)) [GeometricallyConnected g]
    (M : CurveModel (AlgebraicClosure k) (RatFunc (AlgebraicClosure k)))
    [IsIntegral (Limits.pullback (specMap k (AlgebraicClosure k)) f : Scheme)]
    [CompactSpace (Limits.pullback (specMap k (AlgebraicClosure k)) f : Scheme)]
    (j : (Limits.pullback (specMap k (AlgebraicClosure k)) f : Scheme) ⟶ M.C)
    [IsOpenImmersion j]
    (hbase : j ≫ M.toBase = Limits.pullback.fst (specMap k (AlgebraicClosure k)) f)
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    {Λ Λ' : Type} [Field Λ] [Field Λ'] [IsSepClosed Λ] [IsSepClosed Λ']
    (x : Spec (.of Λ) ⟶ X) (y : Spec (.of Λ') ⟶ Y) (p : ℕ) [Fact p.Prime]

include hbase hthree in
private theorem proPMetabelianAbelianActionOfSchemeIso_injective_of_rational_model_ambient
    (Ω : Type) [Field Ω]
    [Algebra (Limits.pullback (specMap k (AlgebraicClosure k)) f : Scheme).functionField Ω]
    [IsAlgClosure (Limits.pullback (specMap k (AlgebraicClosure k)) f : Scheme).functionField Ω] :
    Function.Injective (fun I : {I : X ≅ Y // I.hom ≫ g = f} =>
      (proPMetabelianOuterOfSchemeIso k f g I.val I.property x y p).geometricAbelianAction) := by
  let K := AlgebraicClosure k
  let F := RatFunc K
  let U := (Limits.pullback (specMap k K) f : Scheme)
  have hj := Scheme.Hom.denseRange_of_isOpenImmersion j
  let E := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
  let : Algebra F U.functionField := E.toRingHom.toAlgebra
  let : CharZero U.functionField := Algebra.charZero_of_charZero (R := F) (A := U.functionField)
  let : Algebra F Ω := ((algebraMap U.functionField Ω).comp E.toRingHom).toAlgebra
  let : IsScalarTower F U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra.IsIntegral F U.functionField := by
    refine ⟨fun z => ?_⟩
    obtain ⟨t, rfl⟩ := E.surjective z
    exact isIntegral_algebraMap (x := t)
  let : IsAlgClosure F Ω := IsAlgClosure.ofAlgebraic F U.functionField Ω
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (R := U.functionField) (K := Ω)
  let : IsSepClosed Ω := inferInstance
  let : Algebra K Ω := ((algebraMap F Ω).comp (algebraMap K F)).toAlgebra
  let : IsScalarTower K F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : ∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω := fun _ => inferInstance
  let : ∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Ω :=
    fun _ => IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : ∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω := by
    intro v
    apply IsScalarTower.of_algebraMap_eq
    intro t
    exact IsScalarTower.algebraMap_apply K F Ω t
  let Q := M.boundaryNormalizationPrimes (Ω := Ω) j
  exact proPMetabelianAbelianActionOfSchemeIso_injective k f M j hj hbase rfl Q hthree g x y p

include hbase hthree in
/-- A geometric rational model with three boundary places suffices to distinguish
curve isomorphisms by their geometric pro-`p` abelian actions. -/
theorem proPMetabelianAbelianActionOfSchemeIso_injective_of_rational_model :
    Function.Injective (fun I : {I : X ≅ Y // I.hom ≫ g = f} =>
      (proPMetabelianOuterOfSchemeIso k f g I.val I.property x y p).geometricAbelianAction) := by
  let U := (Limits.pullback (specMap k (AlgebraicClosure k)) f : Scheme)
  exact proPMetabelianAbelianActionOfSchemeIso_injective_of_rational_model_ambient
    k f g M j hbase hthree x y p (AlgebraicClosure U.functionField)

include hbase hthree in
/-- A geometric rational model with three boundary places suffices for
injectivity of the natural metabelian outer map. -/
theorem proPMetabelianOuterOfSchemeIso_injective_of_rational_model :
    Function.Injective (fun I : {I : X ≅ Y // I.hom ≫ g = f} =>
      proPMetabelianOuterOfSchemeIso k f g I.val I.property x y p) := by
  intro I J h
  exact proPMetabelianAbelianActionOfSchemeIso_injective_of_rational_model
    k f g M j hbase hthree x y p (congrArg OuterEquiv.geometricAbelianAction h)

end CanonicalChart

end AnabelianGeometry.WeightFiltration
