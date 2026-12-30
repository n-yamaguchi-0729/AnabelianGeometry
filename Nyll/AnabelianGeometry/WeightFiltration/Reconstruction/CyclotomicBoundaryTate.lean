/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.ContinuousRepresentation
public import Nyll.AnabelianGeometry.KummerTheory.AdicKummerClass
public import Nyll.EtaleFundamentalGroups.Inertia.PrimaryRootsPadicParameter
public import Nyll.EtaleFundamentalGroups.Inertia.PrimeToRootsCoordinates
public import Nyll.ProCGroups.Abelian.AbelianProPModule
public import Nyll.ProCGroups.Abelian.PrimaryBoundaryRelations

/-! # Cyclotomic coordinates on the original boundary pro-p map -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.InverseSystems ProCGroups.Completion ProCGroups.Abelian

namespace EtaleFundamentalGroups.Inertia

variable (K : Type) [Field K] [CharZero K]
variable (p : ℕ) [Fact p.Prime]

/-- The original invertible index at a power of p. -/
def cyclotomicPowerIndex (n : ℕ) : InvertibleExponent K :=
  ⟨p ^ n, isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (pow_ne_zero n (Fact.out : p.Prime).ne_zero))⟩

private theorem cyclotomicPowerIndex_succ (n : ℕ) :
    cyclotomicPowerIndex K p n ≤ cyclotomicPowerIndex K p (n + 1) :=
  ⟨p, pow_succ p n⟩

/-- The literal projection to the roots at the specified power of p. -/
def cyclotomicPowerCoordinate (n : ℕ) :
    (primeToRootsSystem K K).inverseLimit →ₜ*
      (primeToRootsSystem K K).X (cyclotomicPowerIndex K p n) :=
  ⟨projectionHom (primeToRootsSystem K K) (cyclotomicPowerIndex K p n),
    (primeToRootsSystem K K).continuous_projection (cyclotomicPowerIndex K p n)⟩

private theorem cyclotomicPowerCoordinate_succ
    (t : (primeToRootsSystem K K).inverseLimit) (n : ℕ) :
    (cyclotomicPowerCoordinate K p (n + 1) t).val ^ p =
      (cyclotomicPowerCoordinate K p n t).val := by
  have h := (primeToRootsSystem K K).projection_compatible t
    (cyclotomicPowerIndex K p n) (cyclotomicPowerIndex K p (n + 1))
    (cyclotomicPowerIndex_succ K p n)
  have hv := congrArg (fun x : rootsOfUnity (p ^ n) K => x.val) h
  change (cyclotomicPowerCoordinate K p (n + 1) t).val ^ (p ^ (n + 1) / p ^ n) =
    (cyclotomicPowerCoordinate K p n t).val at hv
  rwa [pow_succ p n, Nat.mul_div_cancel_left p (pow_pos (Fact.out : p.Prime).pos n)] at hv

/-- Read the compatible Tate family on the original root coordinates. -/
def cyclotomicTateFamily (t : (primeToRootsSystem K K).inverseLimit) :
    TateModule p (Additive Kˣ) :=
  ⟨fun n => Additive.ofMul (cyclotomicPowerCoordinate K p n t).val, by
    intro n
    constructor
    · apply Additive.toMul.injective
      rw [toMul_zsmul, zpow_natCast]
      exact (mem_rootsOfUnity _ _).mp (cyclotomicPowerCoordinate K p n t).property
    · apply Additive.toMul.injective
      rw [toMul_zsmul, zpow_natCast]
      exact cyclotomicPowerCoordinate_succ K p t n⟩

/-- Read the actual root-of-unity coordinates at the powers of the chosen prime. -/
def cyclotomicTateProjection : (primeToRootsSystem K K).inverseLimit →ₜ*
    Multiplicative (TateModule p (Additive Kˣ)) where
  toFun t := Multiplicative.ofAdd (cyclotomicTateFamily K p t)
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    funext n
    exact congrArg (fun z : rootsOfUnity (p ^ n) K => Additive.ofMul z.val)
      ((cyclotomicPowerCoordinate K p n).map_one)
  map_mul' t u := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    funext n
    exact congrArg (fun z : rootsOfUnity (p ^ n) K => Additive.ofMul z.val)
      ((cyclotomicPowerCoordinate K p n).map_mul t u)
  continuous_toFun := by
    change Continuous (cyclotomicTateFamily K p)
    apply TateModule.continuous_of_locallyConstant_coordinates
    intro n
    exact ((IsLocallyConstant.iff_continuous _).mpr
      (cyclotomicPowerCoordinate K p n).continuous).comp
        (fun z => Additive.ofMul z.val)

theorem cyclotomicTateProjection_proj
    (t : (primeToRootsSystem K K).inverseLimit) (n : ℕ) :
    TateModule.proj p (Additive Kˣ) n (cyclotomicTateProjection K p t).toAdd =
      Additive.ofMul (cyclotomicPowerCoordinate K p n t).val := rfl

/-- The actual coefficient Galois action restricts to the original Tate representation. -/
theorem cyclotomicTateProjection_coeff
    {k : Type} [Field k] [Algebra k K] (σ : K ≃ₐ[k] K)
    (t : (primeToRootsSystem K K).inverseLimit) :
    (cyclotomicTateProjection K p (primeToRootsCoefficientMap K K σ.toRingHom t)).toAdd =
      TateModule.rep p (Additive Kˣ) (K ≃ₐ[k] K) σ (cyclotomicTateProjection K p t).toAdd := by
  apply Subtype.ext
  funext n
  apply Additive.toMul.injective
  apply Units.ext
  exact primeToRootsCoefficientMap_scalar K K σ.toRingHom (cyclotomicPowerIndex K p n) t

variable [IsAlgClosed K]

/-- Every compatible original prime-power family lifts to a full roots family. -/
theorem cyclotomicTateProjection_surjective :
    Function.Surjective (cyclotomicTateProjection K p) := by
  intro x
  let z (n : ℕ) : rootsOfUnity (p ^ n) K :=
    ⟨(TateModule.proj p (Additive Kˣ) n x.toAdd).toMul, (mem_rootsOfUnity _ _).mpr (by
      have hz := congrArg Additive.toMul (TateModule.torsion x.toAdd n)
      rwa [toMul_zsmul, zpow_natCast] at hz)⟩
  let C (n : ℕ) := {t | cyclotomicPowerCoordinate K p n t = z n}
  have hn (n : ℕ) : (C n).Nonempty := by
    obtain ⟨t, ht⟩ := primeToRoots_projection_surjective K K (cyclotomicPowerIndex K p n) (z n)
    exact ⟨t, ht⟩
  have hclosed (n : ℕ) : IsClosed (C n) :=
    isClosed_eq (cyclotomicPowerCoordinate K p n).continuous continuous_const
  have hstep (n : ℕ) : C (n + 1) ⊆ C n := by
    intro t ht
    change cyclotomicPowerCoordinate K p (n + 1) t = z (n + 1) at ht
    change cyclotomicPowerCoordinate K p n t = z n
    apply Subtype.ext
    calc
      (cyclotomicPowerCoordinate K p n t).val =
          (cyclotomicPowerCoordinate K p (n + 1) t).val ^ p :=
        (cyclotomicPowerCoordinate_succ K p t n).symm
      _ = (z (n + 1)).val ^ p := congrArg (fun q : rootsOfUnity (p ^ (n + 1)) K => q.val ^ p) ht
      _ = (z n).val := by
        have hz := congrArg Additive.toMul (TateModule.compat x.toAdd n)
        rwa [toMul_zsmul, zpow_natCast] at hz
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hstep hn (hclosed 0).isCompact hclosed
  refine ⟨t, ?_⟩
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext n
  exact congrArg (fun q : rootsOfUnity (p ^ n) K => Additive.ofMul q.val) (Set.mem_iInter.mp ht n)

private theorem cyclotomicPowerCoordinate_proP (n : ℕ) :
    HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      ((primeToRootsSystem K K).X (cyclotomicPowerIndex K p n)) := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  exact HasOpenNormalBasisInClass.of_finite_discrete
    (FiniteGroupClass.pGroup_formation p).quotientClosed
    ⟨inferInstance, IsPGroup.of_card (n := n)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity K (p ^ n))⟩

/-- The primary residual core acts trivially on the cyclotomic Tate module. -/
theorem cyclotomicTateProjection_kills_residualCore :
    proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem K K).inverseLimit ≤
      (cyclotomicTateProjection K p).toMonoidHom.ker := by
  intro t ht
  change cyclotomicTateProjection K p t = 1
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext n
  have hn := primaryResidual_le_proP_kernel p (cyclotomicPowerCoordinate_proP K p n)
    (cyclotomicPowerCoordinate K p n) ht
  exact congrArg (fun z : rootsOfUnity (p ^ n) K => Additive.ofMul z.val) hn

/-- The original cyclotomic projection descends through the actual pro-p quotient. -/
def primaryRootsTateHom :
    ((primeToRootsSystem K K).inverseLimit ⧸
      proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem K K).inverseLimit) →ₜ*
      Multiplicative (TateModule p (Additive Kˣ)) :=
  QuotientGroup.liftₜ _ (cyclotomicTateProjection K p)
    (cyclotomicTateProjection_kills_residualCore K p)

theorem primaryRootsTateHom_mk (t : (primeToRootsSystem K K).inverseLimit) :
    primaryRootsTateHom K p (QuotientGroup.mk t) = cyclotomicTateProjection K p t := rfl

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- Full roots modulo the primary residual core are separated by their Tate coordinates. -/
theorem primaryRootsTateHom_injective : Function.Injective (primaryRootsTateHom K p) := by
  let R := (primeToRootsSystem K K).inverseLimit
  let N := proCResidualCore (FiniteGroupClass.pGroup p) R
  let q : R →ₜ* R ⧸ N := ContinuousMonoidHom.quotientMk N
  let t := primeToRootsGenerator K
  let hb : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) (R ⧸ N) :=
    proCResidualCoreQuotient_hasOpenNormalBasisInClass (FiniteGroupClass.pGroup_formation p)
  let g := padicPowerHom p hb (q t)
  have hg : Function.Surjective g :=
    primaryRoots_padicPower_surjective K K p t (primeToRootsGenerator_generates K)
  apply (MonoidHom.ker_eq_bot_iff (primaryRootsTateHom K p).toMonoidHom).mp
  apply le_antisymm ?_ bot_le
  intro w hw
  obtain ⟨a, rfl⟩ := hg w
  suffices ha : a = 1 from by
    change g a = 1
    rw [ha, map_one]
  apply Multiplicative.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  let f := cyclotomicPowerCoordinate K p n
  let fp := lift_proCResidualCoreQuotient (FiniteGroupClass.pGroup_hereditary p) f
    (cyclotomicPowerCoordinate_proP K p n)
  have hft : fp (q t) = f t :=
    lift_proCResidualCoreQuotient_mk (FiniteGroupClass.pGroup_hereditary p) f
      (cyclotomicPowerCoordinate_proP K p n) t
  have hkill : fp (q t) ^ p ^ n = 1 := by
    rw [hft]
    exact Subtype.ext ((mem_rootsOfUnity _ _).mp (f t).property)
  have hfp (v : R ⧸ N) :
      (fp v).val = (TateModule.proj p (Additive Kˣ) n (primaryRootsTateHom K p v).toAdd).toMul := by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk'_surjective N v
    change (fp (QuotientGroup.mk' N r)).val = (f r).val
    exact congrArg (fun z : rootsOfUnity (p ^ n) K => z.val)
      (lift_proCResidualCoreQuotient_mk (FiniteGroupClass.pGroup_hereditary p) f
        (cyclotomicPowerCoordinate_proP K p n) r)
  have hv : fp (g a) = 1 := by
    apply Subtype.ext
    change primaryRootsTateHom K p (g a) = 1 at hw
    rw [hfp, hw]
    rfl
  have hpow := map_padicPowerHom_eq_finite_power p hb fp (q t) n hkill a.toAdd
  change fp (g a) = fp (q t) ^ (a.toAdd.toZModPow n).val at hpow
  rw [hv, hft] at hpow
  have hu : (f t).val ^ (a.toAdd.toZModPow n).val = 1 :=
    congrArg (fun z : rootsOfUnity (p ^ n) K => z.val) hpow.symm
  have hprim : IsPrimitiveRoot (f t).val (p ^ n) :=
    primeToRoots_projection_isPrimitiveRoot K t (primeToRootsGenerator_generates K)
      (cyclotomicPowerIndex K p n)
  have hzero : (a.toAdd.toZModPow n).val = 0 :=
    hprim.pow_inj (ZMod.val_lt _) (pow_pos (Fact.out : p.Prime).pos n)
      (hu.trans (pow_zero (f t).val).symm)
  change a.toAdd.toZModPow n = (PadicInt.toZModPow n) 0
  rw [map_zero]
  exact (ZMod.val_eq_zero _).mp hzero

/-- The actual primary quotient of full roots is the original cyclotomic Tate module. -/
def primaryRootsTateEquiv :
    ((primeToRootsSystem K K).inverseLimit ⧸
      proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem K K).inverseLimit) ≃ₜ*
      Multiplicative (TateModule p (Additive Kˣ)) := by
  let : T2Space (TateModule p (Additive Kˣ)) :=
    (TateModule.restrictedHomeomorph (Additive Kˣ) p).symm.t2Space
  let : T2Space (Multiplicative (TateModule p (Additive Kˣ))) :=
    (Homeomorph.ofAdd (X := TateModule p (Additive Kˣ))).t2Space
  let f := primaryRootsTateHom K p
  apply ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous
  refine ⟨primaryRootsTateHom_injective K p, ?_⟩
  intro x
  obtain ⟨t, ht⟩ := cyclotomicTateProjection_surjective K p x
  exact ⟨QuotientGroup.mk t, ht⟩

/-- The equivalence is the literal prime-power restriction on full roots. -/
theorem primaryRootsTateEquiv_mk (t : (primeToRootsSystem K K).inverseLimit) :
    primaryRootsTateEquiv K p (QuotientGroup.mk t) = cyclotomicTateProjection K p t := rfl

section Boundary

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

local instance cyclotomicBoundaryAbelianTotallyDisconnected (H : Type u)
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] :
    TotallyDisconnectedSpace (TopologicalAbelianization H) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator H) (Subgroup.isClosed_closedCommutator H)

/-- Transport the actual boundary map into the native cyclotomic Tate module
at the source, and the actual abelian pro-p quotient at the target. -/
def cyclotomicBoundaryHom
    (b : (primeToRootsSystem K K).inverseLimit →ₜ* TopologicalAbelianization G) :
    Multiplicative (TateModule p (Additive Kˣ)) →ₜ* AbelianProPQuotient p G :=
  (primaryQuotientMap p b).comp
    (ContinuousMonoidHom.ofClass (primaryRootsTateEquiv K p).symm)

theorem cyclotomicBoundaryHom_projection
    (b : (primeToRootsSystem K K).inverseLimit →ₜ* TopologicalAbelianization G)
    (t : (primeToRootsSystem K K).inverseLimit) :
    cyclotomicBoundaryHom K p b (cyclotomicTateProjection K p t) =
      QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p)
        (TopologicalAbelianization G)) (b t) := by
  rw [← primaryRootsTateEquiv_mk K p t]
  change primaryQuotientMap p b ((primaryRootsTateEquiv K p).symm
    (primaryRootsTateEquiv K p (QuotientGroup.mk t))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  exact primaryQuotientMap_apply_mk p b t

variable [T2Space G]

/-- Continuity and integral powering give linearity for the canonical p-adic actions. -/
def cyclotomicBoundaryLinear
    (b : (primeToRootsSystem K K).inverseLimit →ₜ* TopologicalAbelianization G) :
    TateModule p (Additive Kˣ) →ₗ[ℤ_[p]] Additive (AbelianProPQuotient p G) := by
  let f := cyclotomicBoundaryHom K p b
  refine { f.toMonoidHom.toAdditiveRight with map_smul' := ?_ }
  intro a x
  have h : (fun z : ℤ_[p] => Additive.ofMul (f (Multiplicative.ofAdd (z • x)))) =
      fun z => z • Additive.ofMul (f (Multiplicative.ofAdd x)) := by
    apply (PadicInt.denseRange_intCast (p := p)).equalizer
    · exact continuous_ofMul.comp
        (f.continuous.comp (continuous_ofAdd.comp (continuous_id.smul continuous_const)))
    · exact continuous_ofMul.comp
        ((padicPowerHom p (AbelianProPQuotient.hasOpenNormalBasisInClass p G)
          (f (Multiplicative.ofAdd x))).continuous.comp continuous_ofAdd)
    · funext n
      change Additive.ofMul (f (Multiplicative.ofAdd ((n : ℤ_[p]) • x))) =
        (n : ℤ_[p]) • Additive.ofMul (f (Multiplicative.ofAdd x))
      have hx : (n : ℤ_[p]) • x = n • x := Int.cast_smul_eq_zsmul ℤ_[p] n x
      have hy : (n : ℤ_[p]) • Additive.ofMul (f (Multiplicative.ofAdd x)) =
          n • Additive.ofMul (f (Multiplicative.ofAdd x)) :=
        Int.cast_smul_eq_zsmul ℤ_[p] n _
      rw [hx, hy]
      exact congrArg Additive.ofMul (f.map_zpow (Multiplicative.ofAdd x) n)
  exact congrFun h a

/-- An equality for the original boundary coefficient action descends to
the same maps between the actual prime-power modules. -/
theorem cyclotomicBoundaryLinear_coeff
    {k : Type} [Field k] [Algebra k K] (σ : K ≃ₐ[k] K)
    (b b' : (primeToRootsSystem K K).inverseLimit →ₜ* TopologicalAbelianization G)
    (F : TopologicalAbelianization G ≃ₜ* TopologicalAbelianization G)
    (h : ∀ t, F (b t) = b' (primeToRootsCoefficientMap K K σ.toRingHom t))
    (x : TateModule p (Additive Kˣ)) :
    (cyclotomicBoundaryLinear K p b'
      (TateModule.rep p (Additive Kˣ) (K ≃ₐ[k] K) σ x)).toMul =
      residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p) F
        (cyclotomicBoundaryLinear K p b x).toMul := by
  obtain ⟨t, ht⟩ := cyclotomicTateProjection_surjective K p (Multiplicative.ofAdd x)
  have hx : (cyclotomicTateProjection K p t).toAdd = x := congrArg Multiplicative.toAdd ht
  subst x
  rw [← cyclotomicTateProjection_coeff K p σ t]
  change cyclotomicBoundaryHom K p b'
      (cyclotomicTateProjection K p (primeToRootsCoefficientMap K K σ.toRingHom t)) =
    residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p) F
      (cyclotomicBoundaryHom K p b (cyclotomicTateProjection K p t))
  rw [cyclotomicBoundaryHom_projection, cyclotomicBoundaryHom_projection,
    residualQuotientContinuousMulEquiv_apply_mk, h]

end Boundary

end EtaleFundamentalGroups.Inertia
