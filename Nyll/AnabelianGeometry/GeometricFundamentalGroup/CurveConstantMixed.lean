/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveConstantAbelianization
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ArithmeticCoverCompactification
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponentNaturality
public import Nyll.ProCGroups.Abelian.MixedKernelFromAbelianCovers
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotientTransitivity
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedComposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeGenericFundamentalGroupSquare
public import Nyll.ProCGroups.Abelian.SigmaMixedMap

/-! # Mixed geometric quotients under extension of algebraically closed constants -/

@[expose] public section

noncomputable section

attribute [local instance] AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.GeometricFundamentalGroup

universe u

attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

private theorem pointTransport_eq_one_iff
    {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {x y : Spec (.of Ω) ⟶ X} (h : x = y) (g : π₁ᵉᵗ(x)) :
    (h ▸ g : π₁ᵉᵗ(y)) = 1 ↔ g = 1 := by
  subst y
  rfl

private theorem abelianization_kills_of_sourceIso
    {X Y Z : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (e : X ≅ Y) (p : Y ⟶ Z) (g : X ⟶ Z)
    (he : e.hom ≫ p = g) (x : Spec (.of Ω) ⟶ X) (t : π₁ᵉᵗ(x))
    (ht : fundamentalGroupHom g x t = 1)
    (hAb : Function.Injective
      (TopologicalAbelianization.map (fundamentalGroupHom p (x ≫ e.hom)))) :
    TopologicalAbelianization.mk π₁ᵉᵗ(x) t = 1 := by
  have hpt : (x ≫ e.hom) ≫ p = x ≫ g :=
    (Category.assoc _ _ _).trans (congrArg (x ≫ ·) he)
  have hmap := fundamentalGroupHom_comp_of_eq e.hom p g he.symm x hpt t
  have h := (pointTransport_eq_one_iff hpt _).mp (hmap.trans ht)
  have h₁ : TopologicalAbelianization.mk π₁ᵉᵗ(x ≫ e.hom)
      (fundamentalGroupHom e.hom x t) = 1 := by
    apply hAb
    rw [TopologicalAbelianization.map_apply_mk, h, map_one, map_one]
  let _ : (FiniteEtale.pullback e.hom).IsEquivalence := by
    unfold AlgebraicGeometry.FiniteEtale.pullback
    infer_instance
  let E := fundamentalGroupEquivOfPullbackEquivalence e.hom x
  apply (TopologicalAbelianization.congr E).injective
  rw [TopologicalAbelianization.congr_apply_mk, map_one]
  exact h₁

private theorem exists_curveCover_coefficient_projection
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {C U N : Scheme.{u}}
    (c : C ⟶ Spec (.of k)) (i : U ⟶ C) (A : FiniteEtale U)
    (n : N ⟶ Spec (.of k)) (j : A.left ⟶ N) (hjn : j ≫ n = A.hom ≫ i ≫ c) :
    let b := Spec.algebraMap k K
    let f := pullback.snd b (i ≫ c)
    ∃ e : pullback A.hom f ≅ pullback b (j ≫ n),
      e.hom ≫ pullback.snd b (j ≫ n) = pullback.fst A.hom f := by
  intro b f
  let g := pullback.fst A.hom f
  let e : pullback A.hom f ≅ pullback b (j ≫ n) :=
    pullbackSymmetry A.hom f ≪≫ pullbackLeftPullbackSndIso b (i ≫ c) A.hom ≪≫
      pullback.congrHom rfl hjn.symm
  let p := pullback.snd b (j ≫ n)
  have he : e.hom ≫ p = g := by
    simp only [e, p, g, Iso.trans_hom, Category.assoc, pullback.congrHom_hom,
      pullback.lift_snd, Category.comp_id]
    rw [pullbackLeftPullbackSndIso_hom_snd, pullbackSymmetry_hom_comp_snd]
  exact ⟨e, he⟩

private theorem exists_smoothProperPair_of_curveCover
    (k K : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [IsAlgClosed K] [Algebra k K]
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U] [CompactSpace U]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (i : U ⟶ C) [IsOpenImmersion i]
    (A : FiniteEtale U) [IsConnected A] :
    ∃ (N : Scheme.{u}) (n : N ⟶ Spec (.of k)) (j : A.left ⟶ N),
      IsIntegral N ∧ IsIntegral A.left ∧ IsProper n ∧ SmoothOfRelativeDimension 1 n ∧
      GeometricallyIntegral n ∧ IsOpenImmersion j ∧ CompactSpace A.left ∧
      j ≫ n = A.hom ≫ i ≫ c := by
  let b := Spec.algebraMap k K
  let _ : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  let _ : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (i ≫ c)
  let _ : IsNormalIntegral C := Smooth.isNormalIntegral_of_isIntegral c
  let _ : IsNormalIntegral U := Smooth.isNormalIntegral_of_isIntegral (i ≫ c)
  let _ : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
  let _ : CompactSpace A.left :=
    QuasiCompact.compactSpace_of_compactSpace (X := A.left) (Y := U) A.hom
  let _ : IrreducibleSpace A.left := inferInstance
  let m : A.left ⟶ Spec (.of k) := A.hom ≫ i ≫ c
  let _ : GeometricallyIrreducible m :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k A.left m
  let _ : GeometricallyConnected (A.hom ≫ i ≫ c) :=
    GeometricallyIrreducible.geometricallyConnected _
  let _ : ConnectedSpace ↑(pullback b (A.hom ≫ i ≫ c)) :=
    GeometricallyConnected.geometrically_connectedSpace (f := A.hom ≫ i ≫ c) b
      (pullback.snd b (A.hom ≫ i ≫ c)) (pullback.fst b (A.hom ≫ i ≫ c))
      (IsPullback.of_hasPullback b (A.hom ≫ i ≫ c)).flip
  obtain ⟨N, n, j, d, hp, hs, hg, hj, _, hn, hd, _⟩ :=
    exists_connectedCover_geometricallyIntegral_compactification (κ := K) c i A
  let _ : IsIntegral N := GeometricallyIntegral.isIntegral_of_subsingleton n
  have hjn : j ≫ n = A.hom ≫ i ≫ c := by
    rw [hn, ← Category.assoc, hd, Category.assoc]
  exact ⟨N, n, j, inferInstance, inferInstance, hp, hs, hg, hj, inferInstance, hjn⟩

private theorem cover_abelianization_kills_of_projection_eq_one
    (k K : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [IsAlgClosed K] [Algebra k K]
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U] [CompactSpace U]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (i : U ⟶ C) [IsOpenImmersion i]
    (A : FiniteEtale U) [IsConnected A]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶
      pullback A.hom (pullback.snd (Spec.algebraMap k K) (i ≫ c)))
    (t : π₁ᵉᵗ(x))
    (ht : fundamentalGroupHom
      (pullback.fst A.hom (pullback.snd (Spec.algebraMap k K) (i ≫ c))) x t = 1) :
    TopologicalAbelianization.mk π₁ᵉᵗ(x) t = 1 := by
  let b := Spec.algebraMap k K
  let f := pullback.snd b (i ≫ c)
  let g := pullback.fst A.hom f
  obtain ⟨N, n, j, hN, hA, hp, hs, hg, hj, hCompact, hjn⟩ :=
    exists_smoothProperPair_of_curveCover k K c i A
  obtain ⟨e, he⟩ := exists_curveCover_coefficient_projection (K := K) c i A n j hjn
  let p := pullback.snd b (j ≫ n)
  let _ : IsIntegral (pullback b (j ≫ n)) := originalGeometricOpen_isIntegral k K n j
  let _ : ConnectedSpace ↑(pullback A.hom f) :=
    e.hom.homeomorph.connectedSpace_iff.mpr (inferInstance : ConnectedSpace ↑(pullback b (j ≫ n)))
  exact abelianization_kills_of_sourceIso e p g he x t ht
    (injective_abelianizationMap_constantExtension k K n j (x ≫ e.hom))

/-- Extension of algebraically closed constants in characteristic zero
identifies the geometric mixed quotient by its actual projection. -/
theorem ker_le_mixedKernel_constantExtension
    (sigma : Set ℕ) (k K : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [IsAlgClosed K] [Algebra k K]
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U] [CompactSpace U]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (i : U ⟶ C) [IsOpenImmersion i]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) (i ≫ c)) :
    let f := pullback.snd (Spec.algebraMap k K) (i ≫ c)
    (fundamentalGroupHom f x).ker ≤ MixedAbelianProSigma.kernel sigma π₁ᵉᵗ(x) := by
  intro f
  let b := Spec.algebraMap k K
  let _ : GeometricallyIntegral c := geometricallyIntegral_of_isAlgClosed c
  let _ : IsIntegral (pullback b (i ≫ c)) := originalGeometricOpen_isIntegral k K c i
  let _ : GeometricallyIrreducible b :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k _ b
  let _ : GeometricallyConnected b := GeometricallyIrreducible.geometricallyConnected b
  let _ : GeometricallyConnected f := inferInstanceAs
    (GeometricallyConnected (pullback.snd b (i ≫ c)))
  let _ : UniversallyOpen f := inferInstanceAs (UniversallyOpen (pullback.snd b (i ≫ c)))
  refine MixedAbelianProSigma.ker_le_mixedKernel_of_abelian_cover_comparisons sigma
    (fundamentalGroupHom f x)
    (fundamentalGroupHom_surjective_of_universallyOpen_geometricallyConnected f x)
    (injective_abelianizationMap_constantExtension k K c i x) ?_
  intro V _
  obtain ⟨A, hA, a, ha⟩ :=
    exists_galois_object_point_stabilizer_eq_any_universe (fiber (x ≫ f)) V
  let _ : IsGalois A := hA
  let B := (FiniteEtale.pullback f).obj A
  let z := transportedPointOfCompIso (FiniteEtale.pullback f) (pullbackFiberIso f x) A a
  have hz : (fiber x).map (𝟙 B) z =
      transportedPointOfCompIso (FiniteEtale.pullback f) (pullbackFiberIso f x) A a := by
    change (fiber x).map (𝟙 B) z = z
    exact (congrArg (fun g : (fiber x).obj B ⟶ (fiber x).obj B => g z)
      ((fiber x).map_id B)).trans (FintypeCat.id_apply _ _)
  obtain ⟨E, F, hEF⟩ := exists_fundamentalGroup_square_of_galoisPullbackComponent
    f x A hA a B (𝟙 B) z hz inferInstance
  rw [← ha]
  intro _ y hy
  obtain ⟨t, rfl⟩ := E.surjective y
  have htf : fundamentalGroupHom ((𝟙 B : B ⟶ B).left ≫ pullback.fst A.hom f)
      (fiberObjEquivHom x B z).left t = 1 := by
    apply F.injective
    rw [map_one, hEF t]
    exact Subtype.ext hy
  have hid : (𝟙 B : B ⟶ B).left ≫ pullback.fst A.hom f = pullback.fst A.hom f :=
    Category.id_comp _
  have ht₁ : fundamentalGroupHom (pullback.fst A.hom f)
      (fiberObjEquivHom x B z).left t = 1 := by
    have h (g : B.left ⟶ A.left) (hg : fundamentalGroupHom g
        (fiberObjEquivHom x B z).left t = 1) : g = pullback.fst A.hom f →
        fundamentalGroupHom (pullback.fst A.hom f)
          (fiberObjEquivHom x B z).left t = 1 := by
      rintro rfl
      exact hg
    exact h _ htf hid
  have hAb := cover_abelianization_kills_of_projection_eq_one k K c i A
    (fiberObjEquivHom x B z).left t ht₁
  exact (TopologicalAbelianization.congr_apply_mk E t).symm.trans
    ((congrArg (TopologicalAbelianization.congr E) hAb).trans (map_one _))

/-- The comparison maps on the geometric mixed quotient and its full
abelianization are both induced by the actual projection. -/
theorem exists_mixedAndAbelianEquiv_constantExtension
    (sigma : Set ℕ) (k K : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [IsAlgClosed K] [Algebra k K]
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U] [CompactSpace U]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (i : U ⟶ C) [IsOpenImmersion i]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) (i ≫ c)) :
    let f := pullback.snd (Spec.algebraMap k K) (i ≫ c)
    let G := π₁ᵉᵗ(x)
    let H := π₁ᵉᵗ(x ≫ f)
    ∃ (e : MixedAbelianProSigma.Quotient (G := G) sigma ≃ₜ*
        MixedAbelianProSigma.Quotient (G := H) sigma)
      (E : TopologicalAbelianization G ≃ₜ* TopologicalAbelianization H),
      (∀ t : G, e (MixedAbelianProSigma.mk sigma t) =
        MixedAbelianProSigma.mk sigma (fundamentalGroupHom f x t)) ∧
      (∀ v, E v = TopologicalAbelianization.map (fundamentalGroupHom f x) v) ∧
      ∀ v : TopologicalAbelianization G,
        TopologicalAbelianization.congr e
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) v) =
        TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (E v) := by
  intro f G H
  let b := Spec.algebraMap k K
  let _ : GeometricallyIntegral c := geometricallyIntegral_of_isAlgClosed c
  let _ : IsIntegral (pullback b (i ≫ c)) := originalGeometricOpen_isIntegral k K c i
  let _ : GeometricallyIrreducible b :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k _ b
  let _ : GeometricallyConnected b := GeometricallyIrreducible.geometricallyConnected b
  let _ : GeometricallyConnected f := inferInstanceAs
    (GeometricallyConnected (pullback.snd b (i ≫ c)))
  let _ : UniversallyOpen f := inferInstanceAs (UniversallyOpen (pullback.snd b (i ≫ c)))
  let q : G →ₜ* H := fundamentalGroupHom f x
  have hq : Function.Surjective q :=
    fundamentalGroupHom_surjective_of_universallyOpen_geometricallyConnected f x
  have hk : q.ker ≤ MixedAbelianProSigma.kernel sigma G :=
    ker_le_mixedKernel_constantExtension sigma k K c i x
  have hqAb : Function.Bijective (TopologicalAbelianization.map q) :=
    ⟨injective_abelianizationMap_constantExtension k K c i x,
      TopologicalAbelianization.surjective_map_of_surjective q hq⟩
  let E := ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    (TopologicalAbelianization.map q).toMonoidHom
    (TopologicalAbelianization.map q).continuous_toFun hqAb
  have h := MixedAbelianProSigma.kernel_eq_comap_of_ker_le_mixedKernel sigma q hq hk
  have hm : (MixedAbelianProSigma.kernel sigma G).map q.toMonoidHom =
      MixedAbelianProSigma.kernel sigma H := by
    rw [h, Subgroup.map_comap_eq_self_of_surjective hq]
  let e := QuotientGroup.mapContinuousMulEquivOfSurjective q hq hm hk
  refine ⟨e, E, fun _ => rfl, fun _ => rfl, ?_⟩
  intro v
  obtain ⟨t, rfl⟩ := TopologicalAbelianization.surjective_mk G v
  rfl

private theorem pointConjAut_eq_transport
    {U : Scheme.{u}} {Ω : Type u} [Field Ω] {x y : Spec (.of Ω) ⟶ U}
    (h : x = y) (g : Aut (fiber x)) :
    (eqToIso (congrArg fiber h)).conjAut g = h ▸ g := by
  subst y
  rfl

/-- The comparison of geometric groups under extension of algebraically closed
constants respects the coefficient actions in a commuting square. The path
difference gives one conjugation on the mixed quotient and vanishes on the
full abelianization. -/
theorem exists_mixedAndAbelianEquiv_constantExtension_coefficientActions
    (sigma : Set ℕ) (k K : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [IsAlgClosed K] [Algebra k K]
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U] [CompactSpace U]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (i : U ⟶ C) [IsOpenImmersion i]
    {W : Scheme.{u}} [ConnectedSpace W] (P : W ⟶ U) (d : W ⟶ Spec (.of K))
    (hP : IsPullback d P (Spec.algebraMap k K) (i ≫ c))
    {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ W) (y : Spec (.of Λ) ⟶ U) (r : fiber (x ≫ P) ≅ fiber y) :
    let q := (ContinuousMonoidHom.ofClass (continuousConjAut r)).comp
      (fundamentalGroupHom P x)
    let G := Aut (fiber x)
    let H := Aut (fiber y)
    ∃ (e : MixedAbelianProSigma.Quotient (G := G) sigma ≃ₜ*
        MixedAbelianProSigma.Quotient (G := H) sigma)
      (E : TopologicalAbelianization G ≃ₜ* TopologicalAbelianization H),
      (∀ t : G, e (MixedAbelianProSigma.mk sigma t) =
        MixedAbelianProSigma.mk sigma (q t)) ∧
      (∀ v, E v = TopologicalAbelianization.map q v) ∧
      (∀ v : TopologicalAbelianization G,
        TopologicalAbelianization.congr e
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) v) =
        TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (E v)) ∧
      ∀ (a : W ⟶ W) (b : U ⟶ U), P ≫ b = a ≫ P →
        ∀ (s : fiber (x ≫ a) ≅ fiber x) (t : fiber (y ≫ b) ≅ fiber y),
        let h := (ContinuousMonoidHom.ofClass (continuousConjAut s)).comp
          (fundamentalGroupHom a x)
        let h' := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
          (fundamentalGroupHom b y)
        (∀ v, E (TopologicalAbelianization.map h v) = TopologicalAbelianization.map h' (E v)) ∧
        ∃ z, ∀ v, e (MixedAbelianProSigma.map sigma h v) =
          z * MixedAbelianProSigma.map sigma h' (e v) * z⁻¹ := by
  intro q G H
  let f := Limits.pullback.snd (Spec.algebraMap k K) (i ≫ c)
  let J := hP.isoPullback
  have hJ : J.hom ≫ f = P := hP.isoPullback_hom_snd
  let x₀ := x ≫ J.hom
  let _ : GeometricallyIntegral c := geometricallyIntegral_of_isAlgClosed c
  let _ : IsIntegral (Limits.pullback (Spec.algebraMap k K) (i ≫ c)) :=
    originalGeometricOpen_isIntegral k K c i
  let _ : (FiniteEtale.pullback J.hom).IsEquivalence := by
    unfold AlgebraicGeometry.FiniteEtale.pullback
    infer_instance
  let L := fundamentalGroupEquivOfPullbackEquivalence J.hom x
  obtain ⟨e₀, E₀, he₀, hE₀, _⟩ :=
    exists_mixedAndAbelianEquiv_constantExtension sigma k K c i x₀
  have hx : (x ≫ J.hom) ≫ f = x ≫ P :=
    (Category.assoc x J.hom f).trans (congrArg (x ≫ ·) hJ)
  let r₀ := eqToIso (congrArg fiber hx)
  let R := continuousConjAut (r₀ ≪≫ r)
  have hq (v : G) : R (fundamentalGroupHom f x₀ (L v)) = q v := by
    change (r₀ ≪≫ r).conjAut (fundamentalGroupHom f (x ≫ J.hom)
      (fundamentalGroupHom J.hom x v)) = r.conjAut (fundamentalGroupHom P x v)
    rw [Iso.trans_conjAut]
    exact congrArg r.conjAut ((pointConjAut_eq_transport hx _).trans
      (fundamentalGroupHom_comp_of_eq J.hom f P hJ.symm x hx v))
  let e := (MixedAbelianProSigma.congr sigma L).trans
    (e₀.trans (MixedAbelianProSigma.congr sigma R))
  let E := (TopologicalAbelianization.congr L).trans (E₀.trans (TopologicalAbelianization.congr R))
  have he (v : G) : e (MixedAbelianProSigma.mk sigma v) = MixedAbelianProSigma.mk sigma (q v) := by
    change MixedAbelianProSigma.congr sigma R (e₀
      (MixedAbelianProSigma.congr sigma L (MixedAbelianProSigma.mk sigma v))) = _
    rw [MixedAbelianProSigma.congr_apply_mk, he₀, MixedAbelianProSigma.congr_apply_mk, hq]
  have hE (v : TopologicalAbelianization G) : E v = TopologicalAbelianization.map q v := by
    obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_mk G v
    change TopologicalAbelianization.congr R (E₀
      (TopologicalAbelianization.congr L (TopologicalAbelianization.mk G w))) =
      TopologicalAbelianization.mk H (q w)
    rw [TopologicalAbelianization.congr_apply_mk, hE₀]
    change TopologicalAbelianization.congr R
      (TopologicalAbelianization.mk _ (fundamentalGroupHom f x₀ (L w))) = _
    rw [TopologicalAbelianization.congr_apply_mk, hq]
  refine ⟨e, E, he, hE, ?_, ?_⟩
  · intro v
    obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_mk G v
    change TopologicalAbelianization.mk _ (e (MixedAbelianProSigma.mk sigma w)) =
      TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)
        (E (TopologicalAbelianization.mk G w))
    rw [he, hE]
    rfl
  intro a b hab s t h h'
  obtain ⟨z, hz⟩ := exists_relativeGenericFundamentalGroupSquare_up_to_inner
    P P a b hab x x y y r r s t
  have hcomm (v : G) : q (h v) = z * h' (q v) * z⁻¹ := hz v
  constructor
  · intro v
    obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_mk G v
    let qAb := TopologicalAbelianization.mk H
    change E (TopologicalAbelianization.mk G (h w)) =
      TopologicalAbelianization.map h' (E (TopologicalAbelianization.mk G w))
    rw [hE, hE]
    change qAb (q (h w)) = qAb (h' (q w))
    rw [hcomm, map_mul, map_mul, map_inv, mul_comm (qAb z), mul_assoc, mul_inv_cancel, mul_one]
  · let qMix := MixedAbelianProSigma.mk sigma (G := H)
    refine ⟨qMix z, fun v => ?_⟩
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (MixedAbelianProSigma.kernel sigma G) v
    change e (MixedAbelianProSigma.map sigma h (MixedAbelianProSigma.mk sigma w)) =
      qMix z * MixedAbelianProSigma.map sigma h' (e (MixedAbelianProSigma.mk sigma w)) * (qMix z)⁻¹
    rw [MixedAbelianProSigma.map_apply_mk, he, he, MixedAbelianProSigma.map_apply_mk]
    change qMix (q (h w)) = _
    rw [hcomm, map_mul, map_mul, map_inv]

end AnabelianGeometry.GeometricFundamentalGroup
