/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CuspPeriodicLinearPart
public import Nyll.AnabelianGeometry.WeightFiltration.AlignedBoundaryGeometricGaloisAction
public import Nyll.AnabelianGeometry.WeightFiltration.GeometricPrimaryFunctoriality
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryArithmeticWeight
public import Nyll.EtaleFundamentalGroups.Inertia.PrimaryRootsPadicParameter
public import Nyll.ProCGroups.Abelian.PrimaryBoundaryRelations
import Mathlib.Algebra.Group.Pi.Hom

/-! # Frobenius periodicity on the original abelian cusp fibre -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia NeronModelInfra SchemeTheory
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Completion
open AnabelianGeometry.CuspidalInertia

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance primaryFrobeniusAbelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

private theorem continuousPiCoprod_apply
    {S R A : Type*} [Fintype S] [Group R] [TopologicalSpace R]
    [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    (b : S → R →ₜ* A) (x : S → R) :
    continuousPiCoprod b x = ∏ s, b s (x s) := by
  change Finset.univ.noncommProd (fun s => b s (x s)) (fun _ _ _ _ _ => Commute.all _ _) = _
  exact Finset.noncommProd_eq_prod _ _

private theorem no_periodic_classes_congr_subgroup
    {G : Type*} [CommGroup G] (f : MulAut G) (S T : Subgroup G) (h : S = T)
    (hfix : ∀ (hS : S.map f.toMonoidHom = S) (n : ℕ), 0 < n → ∀ x : G ⧸ S,
      (QuotientGroup.congr S S f hS ^ n) x = x → x = 1) :
    ∀ (hT : T.map f.toMonoidHom = T) (n : ℕ), 0 < n → ∀ x : G ⧸ T,
      (QuotientGroup.congr T T f hT ^ n) x = x → x = 1 := by
  subst T
  exact hfix

private theorem primaryTuple_action
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    {A S : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] [Fintype S]
    (p : ℕ) [Fact p.Prime] (F : A ≃ₜ* A)
    (B : S → (primeToRootsSystem K K).inverseLimit →ₜ* A)
    (τ : Equiv.Perm S) (σ : K ≃+* K) (q : ℕ)
    (hχ : (cyclotomicCharacter K p σ : ℤ_[p]) = (q : ℤ_[p]))
    (h : ∀ t r, F (B t r) = B (τ t) (primeToRootsCoefficientMap K K σ.toRingHom r)) :
    let B' (t : S) := primaryQuotientMap p (B t)
    let P := continuousPiCoprod B'
    let f := residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p) F
    ∀ r, f (P r) = P (fun t => r (τ⁻¹ t) ^ q) := by
  intro B' P f r
  let R := (primeToRootsSystem K K).inverseLimit
  let qR : R →ₜ* R ⧸ proCResidualCore (FiniteGroupClass.pGroup p) R :=
    ContinuousMonoidHom.quotientMk _
  let qA := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) A)
  let hR := proCResidualCoreQuotient_hasOpenNormalBasisInClass (G := R)
    (FiniteGroupClass.pGroup_formation p)
  have hcoord (t : S) (v : R ⧸ proCResidualCore (FiniteGroupClass.pGroup p) R) :
      f (B' t v) = B' (τ t) (v ^ q) := by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ v
    change f (B' t (qR u)) = B' (τ t) (qR u ^ q)
    have hp : qR (primeToRootsCoefficientMap K K σ.toRingHom u) = qR u ^ q := by
      have hr := primeToRoots_coefficient_eq_padicPower K K p hR qR σ u
      rw [hχ] at hr
      exact hr.trans (by
        simpa only [Int.cast_natCast, zpow_natCast] using padicPowerHom_int p hR (qR u) (q : ℤ))
    calc
      f (B' t (qR u)) = qA (F (B t u)) := rfl
      _ = qA (B (τ t) (primeToRootsCoefficientMap K K σ.toRingHom u)) := congrArg qA (h t u)
      _ = B' (τ t) (qR u ^ q) := by
        have hm := primaryQuotientMap_apply_mk p (B (τ t))
          (primeToRootsCoefficientMap K K σ.toRingHom u)
        exact hm.symm.trans (congrArg (B' (τ t)) hp)
  rw [continuousPiCoprod_apply, continuousPiCoprod_apply]
  exact (map_prod f (fun t => B' t (r t)) Finset.univ).trans
    ((Finset.prod_congr rfl (fun t _ => hcoord t (r t))).trans
      (Fintype.prod_equiv τ _ _ (fun t => by
        rw [show τ⁻¹ (τ t) = t from τ.symm_apply_apply t])))

variable
    (k K : Type) [Field k] [Field K] [CharZero K] [IsAlgClosed K] [Algebra k K] [IsSepClosure k K]
    {C U : Scheme} [CompactSpace C] [QuasiSeparatedSpace C]
    [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) (i : U ⟶ C) [IsOpenImmersion i]
    [IsIntegral (pullback (specMap k K) c)]
    [IsNormalIntegral (pullback (specMap k K) c)]
    [IsLocallyNoetherian (pullback (specMap k K) c)]
    [IsIntegral (pullback (specMap k K) (i ≫ c))]
    [CompactSpace (pullback (specMap k K) (i ≫ c) : Scheme)]
    {F : Type} [Field F] [Algebra K F] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    (M : CurveModel K F) (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase)
    (j : pullback (specMap k K) (i ≫ c) ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k K) =
      pullback.snd (specMap k K) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k K) (i ≫ c))
    [Algebra F (pullback (specMap k K) (i ≫ c)).functionField]
    (hfield : algebraMap F (pullback (specMap k K) (i ≫ c)).functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra (pullback (specMap k K) (i ≫ c)).functionField Ω]
    [Algebra F Ω]
    [IsScalarTower F (pullback (specMap k K) (i ≫ c)).functionField Ω]
    [IsSepClosed Ω] [IsSepClosure (pullback (specMap k K) (i ≫ c)).functionField Ω]
    [IsSepClosure F Ω]
    [∀ s : M.openBoundaryPlaces j, Algebra s.val.toValuationSubring Ω]
    [∀ s : M.openBoundaryPlaces j, IsScalarTower s.val.toValuationSubring F Ω]
    [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    [∀ s : M.openBoundaryPlaces j, IsScalarTower K s.val.toValuationSubring Ω]
    (Q : ∀ s : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω))
    [∀ s, (Q s).IsMaximal]

local notation "Y" => pullback (specMap k K) (i ≫ c)
local notation "y" => Scheme.genericExtensionMorphism (Y : Scheme) Ω
local notation "J₀" => coefficientModelMap (specMap k K) c i
local notation "B₀" => M.openBoundaryPlaces j

omit [IsSepClosure k K] [CompactSpace C] [QuasiSeparatedSpace C] [CompactSpace U]
  [QuasiSeparatedSpace U] [IsOpenImmersion i] [Algebra k Ω] [IsScalarTower k K Ω] in
include heC hproj hbase hj hfield in
private theorem primaryBoundaryTuple_exact
    (p : ℕ) [Fact p.Prime] (s : B₀) :
    let R := (primeToRootsSystem K K).inverseLimit
    let R' := R ⧸ proCResidualCore (FiniteGroupClass.pGroup p) R
    let : Fintype B₀ := (M.openBoundaryPlaces_finite j).fintype
    let B (t : B₀) := boundaryPlaceInertiaHom M j hj hfield Q t
    let P := continuousPiCoprod (fun t => primaryQuotientMap p (B t))
    let K' := AbelianProPQuotient.map p (fundamentalGroupHom J₀ y)
    (∀ r : B₀ → R', P r = 1 ↔ ∀ i j, r i = r j) ∧
      K'.toMonoidHom.ker = P.toMonoidHom.range := by
  classical
  intro R R' hfinite B P K'
  let A := TopologicalAbelianization π₁ᵉᵗ(y)
  let qR := ContinuousMonoidHom.quotientMk (proCResidualCore (FiniteGroupClass.pGroup p) R)
  let qA := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) A)
  let B' (t : B₀) := primaryQuotientMap p (B t)
  have hdiag (r : B₀ → R') : P r = 1 ↔ ∀ i j, r i = r j := by
    rw [continuousPiCoprod_apply]
    constructor
    · apply primaryQuotient_boundary_relation_is_diagonal p B
      intro t ht
      exact (boundaryInertiaMap_eq_one_iff M j hj hfield Q t).mp
        ((continuousPiCoprod_apply B t).trans ht)
    · intro hr
      have he : r = fun _ => r s := funext (fun t => hr t s)
      rw [he]
      apply primaryQuotient_boundary_diagonal_relation p B
      intro t
      exact (continuousPiCoprod_apply B (fun _ => t)).symm.trans
        (boundaryInertiaMap_constant_eq_one M j hj hfield Q t)
  have hJ₀ : J₀ = j ≫ (eC ≪≫ pullbackSymmetry c (specMap k K)).hom := by
    apply pullback.hom_ext
    · simp only [coefficientModelMap, Iso.trans_hom, Category.assoc, pullback.lift_fst,
        pullbackSymmetry_hom_comp_fst, heC, hbase]
    · simp only [coefficientModelMap, Iso.trans_hom, Category.assoc, pullback.lift_snd,
        pullbackSymmetry_hom_comp_snd, hproj]
  let : IsOpenImmersion J₀ := by rw [hJ₀]; infer_instance
  have hfull : (boundaryInertiaMap M j hj hfield Q).toMonoidHom.range =
      (compactificationAbelianizationMap J₀ y).toMonoidHom.ker := by
    have h := compactificationAbelianizationMap_ker_postcomp_iso j y
      (eC ≪≫ pullbackSymmetry c (specMap k K))
    rw [← hJ₀] at h
    exact (boundaryInertiaMap_range M j hj hfield Q).trans h.symm
  have hcomm (r : B₀ → R) :
      P (fun t => qR (r t)) = qA (boundaryInertiaMap M j hj hfield Q r) := by
    rw [continuousPiCoprod_apply]
    change (∏ t, B' t (qR (r t))) = qA (continuousPiCoprod B r)
    rw [continuousPiCoprod_apply]
    exact (Finset.prod_congr rfl (fun t _ => primaryQuotientMap_apply_mk p (B t) (r t))).trans
      (map_prod qA (fun t => B t (r t)) Finset.univ).symm
  have hbound : K'.toMonoidHom.ker = P.toMonoidHom.range := by
    rw [AbelianProPQuotient.ker_map_eq_primary_image p (fundamentalGroupHom J₀ y)
      (fundamentalGroupHom_surjective_of_isOpenImmersion J₀ y)]
    change (compactificationAbelianizationMap J₀ y).toMonoidHom.ker.map qA = _
    rw [← hfull]
    let q := MonoidHom.piMap (fun _ : B₀ => qR.toMonoidHom)
    have hqs : Function.Surjective q :=
      Function.Surjective.piMap (fun _ : B₀ => QuotientGroup.mk'_surjective _)
    have heq : P.toMonoidHom.comp q =
        qA.comp (boundaryInertiaMap M j hj hfield Q).toMonoidHom :=
      MonoidHom.ext hcomm
    ext z
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨q t, DFunLike.congr_fun heq t⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨t, rfl⟩ := hqs a
      exact ⟨_, ⟨t, rfl⟩, (DFunLike.congr_fun heq t).symm⟩
  exact ⟨hdiag, hbound⟩

omit [CompactSpace C] [QuasiSeparatedSpace C] [IsOpenImmersion i]
  [IsIntegral (pullback (specMap k K) c)] [IsNormalIntegral (pullback (specMap k K) c)]
  [IsLocallyNoetherian (pullback (specMap k K) c)] [Algebra.EssFiniteType K F]
  [IsCurveOver K F] in
include heC hproj hbase hj hfield in
private theorem primaryBoundaryTuple_permAction
    (p : ℕ) [Fact p.Prime]
    (hcoef : y ≫ pullback.fst (specMap k K) (i ≫ c) = ξ K Ω)
    (hactual : (y ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k K Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso ((y ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c))
        (ξ k K)).some).symm)
    (σ : Gal(K/k)) (q : ℕ)
    (hχ : (cyclotomicCharacter K p σ.toRingEquiv : ℤ_[p]) = (q : ℤ_[p])) :
    let R := (primeToRootsSystem K K).inverseLimit
    let R' := R ⧸ proCResidualCore (FiniteGroupClass.pGroup p) R
    let : Fintype B₀ := (M.openBoundaryPlaces_finite j).fintype
    let B (t : B₀) := boundaryPlaceInertiaHom M j hj hfield Q t
    let P := continuousPiCoprod (fun t => primaryQuotientMap p (B t))
    let f := (geometricPrimaryGaloisAut k K (i ≫ c) y p σ).toMulEquiv
    ∃ τ : Equiv.Perm B₀, ∀ r : B₀ → R', f (P r) = P (fun t => r (τ⁻¹ t) ^ q) := by
  intro R R' hfinite B P f
  obtain ⟨_, γ, _, _, _, _, hγ, hAct⟩ :=
    boundary_geometric_root_action_of_alignedComparison k K c i M eC heC
      j hj hproj hbase hfield Q hcoef hactual halign σ
  let τ : Equiv.Perm B₀ :=
    { toFun := fun t => ⟨γ • t.val, (hγ t.val).mp t.property⟩
      invFun := fun t => ⟨γ⁻¹ • t.val,
        (hγ (γ⁻¹ • t.val)).mpr ((smul_inv_smul γ t.val).symm ▸ t.property)⟩
      left_inv := fun t => Subtype.ext (inv_smul_smul γ t.val)
      right_inv := fun t => Subtype.ext (smul_inv_smul γ t.val) }
  have haction (r : B₀ → R') : f (P r) = P (fun t => r (τ⁻¹ t) ^ q) :=
    primaryTuple_action K p (geometricAbelianGaloisContinuousAut k K U (i ≫ c) y σ)
      B τ σ.toRingEquiv q hχ hAct r
  exact ⟨τ, haction⟩

omit [IsOpenImmersion i] in
include heC hproj hbase hj hfield in
/-- The primary weight sequence forces the linear action on the actual
abelian cusp fibre to have no nonidentity periodic points. -/
theorem primaryCuspQuotient_no_periodic_of_aligned_frobenius
    (p : ℕ) [Fact p.Prime] (s t₀ : B₀) (ht₀ : t₀ ≠ s)
    (hcoef : y ≫ pullback.fst (specMap k K) (i ≫ c) = ξ K Ω)
    (hactual : (y ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k K Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso ((y ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c))
        (ξ k K)).some).symm)
    (σ : Gal(K/k)) (q : ℕ) (hq : 1 < q)
    (hχ : (cyclotomicCharacter K p σ.toRingEquiv : ℤ_[p]) = (q : ℤ_[p]))
    (hproper : ∀ (n : ℕ), 0 < n → ∀ v,
      geometricPrimaryGaloisAut k K c (y ≫ J₀) p (σ ^ n) v = v → v = 1) :
    let b := primaryQuotientMap p (boundaryPlaceInertiaHom M j hj hfield Q s)
    let S := b.toMonoidHom.range
    let f := (geometricPrimaryGaloisAut k K (i ≫ c) y p σ).toMulEquiv
    ∀ (hS : S.map f.toMonoidHom = S) (n : ℕ), 0 < n → ∀ v,
      (QuotientGroup.congr S S f hS ^ n) v = v → v = 1 := by
  classical
  intro b S f hS n hn v hv
  let R := (primeToRootsSystem K K).inverseLimit
  let R' := R ⧸ proCResidualCore (FiniteGroupClass.pGroup p) R
  let : Fintype B₀ := (M.openBoundaryPlaces_finite j).fintype
  let B (t : B₀) := boundaryPlaceInertiaHom M j hj hfield Q t
  let B' (t : B₀) := primaryQuotientMap p (B t)
  let P := continuousPiCoprod B'
  let g := (geometricPrimaryGaloisAut k K c (y ≫ J₀) p σ).toMulEquiv
  let K' := AbelianProPQuotient.map p (fundamentalGroupHom J₀ y)
  have hfree : ∀ (r : R') (m : ℕ), 0 < m → r ^ m = 1 → r = 1 := by
    obtain ⟨E⟩ := exists_primaryRoots_padic_equiv K K p
    intro r m hm hr
    apply E.symm.injective
    have he : (m : ℤ_[p]) * (E.symm r).toAdd = 0 := by
      have h := congrArg Multiplicative.toAdd ((map_pow E.symm r m).symm.trans
        ((congrArg E.symm hr).trans E.symm.map_one))
      change m • (E.symm r).toAdd = 0 at h
      simpa only [nsmul_eq_mul] using h
    rw [map_one]
    exact Multiplicative.toAdd.injective
      ((mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hm.ne'))
  obtain ⟨hdiag, hbound⟩ := primaryBoundaryTuple_exact k K c i M eC heC j hj
    hproj hbase hfield Q p s
  change ∀ r : B₀ → R', P r = 1 ↔ ∀ i j, r i = r j at hdiag
  change K'.toMonoidHom.ker = P.toMonoidHom.range at hbound
  have hproper' (m : ℕ) (hm : 0 < m) (x : AbelianProPQuotient p π₁ᵉᵗ(y ≫ J₀))
      (hx : (g ^ m) x = x) : x = 1 := by
    apply hproper m hm x
    have he (m : ℕ) (v : AbelianProPQuotient p π₁ᵉᵗ(y ≫ J₀)) :
        geometricPrimaryGaloisAut k K c (y ≫ J₀) p (σ ^ m) v = (g ^ m) v := by
      induction m generalizing v with
      | zero =>
        rw [pow_zero, pow_zero]
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ v
        change QuotientGroup.mk' _ (geometricAbelianGaloisAction k K C c (y ≫ J₀) 1 a) =
          QuotientGroup.mk' _ a
        rw [map_one]
        rfl
      | succ m ih =>
        rw [pow_succ, geometricPrimaryGaloisAut_mul, pow_succ g, MulAut.mul_apply]
        exact ih (g v)
    exact (he m x).trans hx
  obtain ⟨τ, haction⟩ := primaryBoundaryTuple_permAction k K c i M eC heC j hj hproj hbase
    hfield Q p hcoef hactual halign σ q hχ
  change ∀ r : B₀ → R', f (P r) = P (fun t => r (τ⁻¹ t) ^ q) at haction
  have hs : (P.toMonoidHom.comp (MonoidHom.mulSingle (fun _ : B₀ => R') s)).range = S := by
    have hcomp : P.toMonoidHom.comp (MonoidHom.mulSingle (fun _ : B₀ => R') s) =
        (B' s).toMonoidHom := by
      ext r
      exact MonoidHom.noncommPiCoprod_mulSingle (fun t => (B' t).toMonoidHom)
        (hcomm := fun _ _ _ _ _ => Commute.all _ _) s r
    exact congrArg MonoidHom.range hcomp
  have hbaseChange (a : AbelianProPQuotient p π₁ᵉᵗ(y)) : K' (f a) = g (K' a) :=
    geometricPrimaryGaloisAut_baseChange k K i c y p σ a
  exact no_periodic_classes_congr_subgroup f _ S hs
    (eq_one_of_periodic_mod_cuspLine_of_perm s t₀ ht₀ P.toMonoidHom
      hdiag hfree K'.toMonoidHom hbound f g hbaseChange q hq τ haction hproper')
    hS n hn v hv

end AnabelianGeometry.WeightFiltration
