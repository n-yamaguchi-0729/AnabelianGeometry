/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CuspCoefficientConstruction
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspCoefficientSpan
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspFiberAffineAction
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspPowerCoefficientRecognition
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

/-! # Conjugacy from one marked arithmetic action on the cusp tower -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian ProCGroups.Completion ProCGroups.ProC
open ProCGroups.FiniteGeneration ProCGroups.InverseSystems EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.CuspidalInertia

private theorem semiconj_perm_zpow {X Y : Type*} (f : X → Y)
    (e : Equiv.Perm X) (d : Equiv.Perm Y) (h : Function.Semiconj f e d) (n : ℤ) :
    Function.Semiconj f (e ^ n : Equiv.Perm X) (d ^ n : Equiv.Perm Y) := by
  have hpow (a : Equiv.Perm X) (b : Equiv.Perm Y) (hab : Function.Semiconj f a b) (m : ℕ) :
      Function.Semiconj f (a ^ m : Equiv.Perm X) (b ^ m : Equiv.Perm Y) := by
    induction m with
    | zero =>
      intro x
      rfl
    | succ m ih =>
      intro x
      rw [pow_succ, pow_succ]
      change f ((a ^ m) (a x)) = (b ^ m) (b (f x))
      rw [ih (a x), hab x]
  cases n with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow e d h m
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    apply hpow
    intro x
    apply d.injective
    change d (f (e.symm x)) = d (d.symm (f x))
    exact (h (e.symm x)).symm.trans (by rw [e.apply_symm_apply, d.apply_symm_apply])

local instance markedAbelianizationTDS (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

/-- A marked arithmetic automorphism with cyclotomic scaling determines
conjugacy to the marked inertia parameter once its affine linear part
has no nonidentity periodic classes and the cover classes are independent. -/
theorem exists_cusp_conjugate_of_marked_cyclotomic_powerCovers
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {p : ℕ} [Fact p.Prime] (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G)
    (hA : TopologicallyFinitelyGenerated (TopologicalAbelianization G))
    (hmet : ∀ a ∈ Subgroup.closedCommutator G, ∀ b ∈ Subgroup.closedCommutator G,
      a * b = b * a)
    (I : Subgroup G) (hIclosed : IsClosed (I : Set G))
    (x z : G) (hxI : x ∈ I) (hz : TopologicalAbelianization.mk G z =
      TopologicalAbelianization.mk G x)
    (hc : ∀ i ∈ I, Commute i x)
    (hclose : z ∈ (Subgroup.normalClosure ({x} : Set G)).topologicalClosure)
    (e : G ≃ₜ* G) (a : G) (q : ℕ) (χ : ℤ_[p]ˣ) (hχ : (χ : ℤ_[p]) = (q : ℤ_[p]))
    (hI : (I.map e.toMonoidHom).map (MulAut.conj a).toMonoidHom = I)
    (hzq : e z = z ^ q) (hxq : a * e x * a⁻¹ = x ^ q) :
    let A := TopologicalAbelianization G
    let f := TopologicalAbelianization.mk G
    let hApro := HasOpenNormalBasisInClass.of_surjective (FiniteGroupClass.pGroup_formation p)
      hG (TopologicalAbelianization.mkₜ G) (TopologicalAbelianization.surjective_mk G)
    let : Module ℤ_[p] (Additive A) := abelianProPModule p hApro
    let C : ClosedSubgroup A :=
      ⟨(Subgroup.zpowers (f x)).topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩
    let H := cuspPowerCover (p := p) hA C
    let T (n : ℕ) := DoubleCoset.Quotient ((H n : Subgroup G) : Set G) (I : Set G)
    let b := cuspFiberAffineEquiv e a I hI
    (Function.Injective fun r : ℤ_[p] => r • Additive.ofMul (f x)) →
    (∀ n : ℕ, 0 < n → ∀ v, (b.linear ^ n) v = v → v = 0) →
    (∀ n (hx : x ∈ H n),
      let : (H n : Subgroup G).Normal := inferInstanceAs
        (((cuspPowerCoverAbelian (p := p) hA C n : Subgroup A).comap f).Normal)
      let : CompactSpace (H n : Subgroup G) :=
        isCompact_iff_compactSpace.mp (H n).isClosed.isCompact
      let : Module ℤ_[p] (Additive (TopologicalAbelianization (H n : Subgroup G))) :=
        abelianProPModule p (cuspCoverAbelianization_hasOpenNormalBasis hG (H n))
      Function.Injective (Finsupp.linearCombination ℤ_[p] (fun t : T n =>
        Additive.ofMul (abelianCoverCuspClass (H n : Subgroup G) I x hx hc t)))) →
    ∃ g : G, z = g * x * g⁻¹ := by
  classical
  intro A f hApro moduleA C H T b hfree hlinear hind
  let U := cuspPowerCoverAbelian (p := p) hA C
  let hU := cuspPowerCoverAbelian_antitone (p := p) hA C
  let S := abelianCoverCuspFiberSystem U hU I
  let (n : ℕ) : (H n : Subgroup G).Normal := inferInstanceAs (((U n : Subgroup A).comap f).Normal)
  let (n : ℕ) : CompactSpace (H n : Subgroup G) :=
    isCompact_iff_compactSpace.mp (H n).isClosed.isCompact
  let hHP (n : ℕ) := cuspCoverAbelianization_hasOpenNormalBasis hG (H n)
  let (n : ℕ) : Module ℤ_[p] (Additive (TopologicalAbelianization (H n : Subgroup G))) :=
    abelianProPModule p (hHP n)
  let (n : ℕ) : Fintype (S.X n) := Fintype.ofFinite _
  let J := I.map f
  have hJclosed : IsClosed (J : Set A) :=
    (hIclosed.isCompact.image (TopologicalAbelianization.mkₜ G).continuous).isClosed
  have hC : (C : Subgroup A) ≤ J :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr ⟨x, hxI, rfl⟩) hJclosed
  have hx (n : ℕ) : x ∈ H n := by
    change f x ∈ (C : Subgroup A) ⊔ (powMonoidHom (α := A) (p ^ n)).range
    exact (show (C : Subgroup A) ≤ _ from le_sup_left)
      (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers (f x)))
  have hzH (n : ℕ) : z ∈ H n := by
    change f z ∈ (U n : Subgroup A)
    rw [hz]
    exact hx n
  let F := TopologicalAbelianization.congr e
  have hFx : F (f x) = f x ^ q := by
    have he := congrArg f hxq
    rw [map_mul, map_mul, map_inv, map_pow, mul_comm (f a), mul_inv_cancel_right] at he
    exact (TopologicalAbelianization.congr_apply_mk e x).trans he
  have hmapC : (C : Subgroup A).map F.toMonoidHom = C := by
    let L := padicPowerHom p hApro (f x)
    have hL : L.toMonoidHom.range = C := padicPowerHom_range_eq_closure_zpowers p hApro (f x)
    have he (r : ℤ_[p]) : F (L (Multiplicative.ofAdd r)) =
        L (Multiplicative.ofAdd ((χ : ℤ_[p]) * r)) := by
      have hmap := map_padicPowerHom p hApro hApro
        (ContinuousMonoidHom.toContinuousMonoidHom F) (f x) r
      change F (L (Multiplicative.ofAdd r)) =
        (padicPowerHom p hApro (F (f x))) (Multiplicative.ofAdd r) at hmap
      rw [hFx] at hmap
      change Additive.ofMul (F (L (Multiplicative.ofAdd r))) =
        ((χ : ℤ_[p]) * r) • Additive.ofMul (f x)
      rw [hmap]
      change r • Additive.ofMul (f x ^ q) = ((χ : ℤ_[p]) * r) • Additive.ofMul (f x)
      rw [mul_comm (χ : ℤ_[p]) r, mul_smul, hχ, Nat.cast_smul_eq_nsmul]
      rfl
    rw [← hL]
    ext y
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨_, (he r.toAdd).symm⟩
    · rintro ⟨r, rfl⟩
      refine ⟨L (Multiplicative.ofAdd ((↑χ⁻¹ : ℤ_[p]) * r.toAdd)), ⟨_, rfl⟩, ?_⟩
      change F (L _) = _
      rw [he, ← mul_assoc, Units.mul_inv, one_mul]
      rfl
  have hH (n : ℕ) : (H n : Subgroup G).map e.toMonoidHom = H n :=
    cuspPowerCover_map_eq (p := p) hA C e hmapC n
  let m (n : ℕ) : Equiv.Perm (S.X n) :=
    markedCoverDoubleCosetEquiv e.toMulEquiv _ _ I I a (hH n) hI
  let Q (n : ℕ) := cuspFiberPowerProjection (p := p) hA C I hC n
  have hb (n : ℕ) : Function.Semiconj (Q n) b (m n) :=
    cuspFiberPowerProjection_affine (p := p) hA C I hC n e a (hH n) hI
  have hpow (n d : ℕ) (v : Additive (A ⧸ J)) : Q n ((b ^ d) v) = (m n ^ d) (Q n v) := by
    induction d generalizing v with
    | zero => rfl
    | succ d ih =>
      rw [pow_succ, pow_succ]
      change Q n ((b ^ d) (b v)) = (m n ^ d) (m n (Q n v))
      rw [ih, hb n v]
  let k := orderOf (m 1)
  have hk : 0 < k := orderOf_pos (m 1)
  have hm1 (v : Additive (A ⧸ J)) : ∃ u : Additive (A ⧸ J), (b ^ k) v - v = p • u := by
    have he : Q 1 ((b ^ k) v) = Q 1 v := by
      rw [hpow, pow_orderOf_eq_one]
      rfl
    simpa only [pow_one] using
      (cuspFiberPowerProjection_eq_iff (p := p) hA C I hC 1 ((b ^ k) v) v).mp he
  -- Take one positive power so that the generator acts trivially modulo p.
  let P := Multiplicative ℤ
  let g : P := Multiplicative.ofAdd 1
  have hg : Subgroup.zpowers g = ⊤ := by
    apply top_unique
    intro d _
    exact Subgroup.mem_zpowers_iff.mpr ⟨d.toAdd, by
      change Multiplicative.ofAdd (d.toAdd • (1 : ℤ)) = d
      rw [zsmul_one, Int.cast_id]
      rfl⟩
  let (n : ℕ) : MulAction P (S.X n) :=
    MulAction.compHom _ (zpowersHom (Equiv.Perm (S.X n)) (m n ^ k))
  have hgact (n : ℕ) (t : S.X n) : g • t = (m n ^ k) t := by
    change (((m n ^ k) ^ (1 : ℤ)) : Equiv.Perm (S.X n)) t = _
    rw [zpow_one]
  have hperiod (n : ℕ) : (m n ^ k) ^ (p ^ n) = 1 := by
    apply Equiv.ext
    intro t
    obtain ⟨v, hv⟩ : ∃ v : Additive (A ⧸ J), Q n v = t := by
      obtain ⟨r, rfl⟩ := Quotient.exists_rep t
      exact ⟨Additive.ofMul (QuotientGroup.mk' J (f r)),
        cuspFiberPowerProjection_mk (p := p) hA C I hC n r⟩
    rw [← hv, ← pow_mul, ← hpow, pow_mul]
    apply (cuspFiberPowerProjection_eq_iff (p := p) hA C I hC n _ _).mpr
    obtain ⟨u, hu⟩ := affine_primePower_iterate_sub_exists_nsmul (b ^ k) p hm1 n v
    exact ⟨p • u, by rw [hu, pow_succ' p n, mul_nsmul]⟩
  have horbit (n : ℕ) (t : S.X n) : ∃ r : ℕ, Nat.card (MulAction.orbit P t) = p ^ r := by
    apply card_cuspOrbit_of_generator_primePower_period g hg n _ t
    intro u
    change ((zpowersHom (Equiv.Perm (S.X n)) (m n ^ k)) (g ^ (p ^ n))) u = u
    rw [map_pow]
    change (((m n ^ k) ^ (1 : ℤ)) ^ (p ^ n)) u = u
    rw [zpow_one, hperiod]
    rfl
  have hequiv (i j : ℕ) (hij : i ≤ j) (d : P) (t : S.X j) :
      S.map hij (d • t) = d • S.map hij t := by
    have h := abelianCoverCuspFiberSystem_marked_commutes U hU I e.toMulEquiv a hH hI i j hij
    have hkcomm : Function.Semiconj (S.map hij) (m j ^ k : Equiv.Perm (S.X j))
        (m i ^ k : Equiv.Perm (S.X i)) := by
      induction k with
      | zero => intro t; rfl
      | succ l ih =>
        intro t
        rw [pow_succ, pow_succ]
        change S.map hij ((m j ^ l) (m j t)) = (m i ^ l) (m i (S.map hij t))
        rw [ih (m j t), h t]
    exact semiconj_perm_zpow (S.map hij) _ _ hkcomm d.toAdd t
  let E := cuspFiberPowerLimitEquiv (p := p) hA C I hC hApro hJclosed
  let : MulAction P S.inverseLimit := cuspInverseLimitAction S hequiv
  have hE (v : Additive (A ⧸ J)) : E ((b ^ k) v) = g • E v := by
    apply Subtype.ext
    funext n
    change Q n ((b ^ k) v) = g • (show S.X n from Q n v)
    rw [hpow, hgact]
  have hlin (n : ℕ) (hn : 0 < n) (v : Additive (A ⧸ J))
      (hv : ((b ^ k).linear ^ n) v = v) : v = 0 := by
    apply hlinear (k * n) (Nat.mul_pos hk hn) v
    change (AffineEquiv.linearHom (b ^ k) ^ n) v = v at hv
    rw [map_pow AffineEquiv.linearHom b k, ← pow_mul] at hv
    exact hv
  let D (n : ℕ) := TopologicalAbelianization (H n : Subgroup G)
  let Z (n : ℕ) : Additive (D n) :=
    Additive.ofMul (TopologicalAbelianization.mk (H n : Subgroup G) ⟨z, hzH n⟩)
  let X (n : ℕ) (t : S.X n) : Additive (D n) :=
    Additive.ofMul (abelianCoverCuspClass (H n : Subgroup G) I x (hx n) hc t)
  let (n : ℕ) : Finite (T n) := inferInstanceAs (Finite (S.X n))
  have hspan (n : ℕ) : Z n ∈ Submodule.span ℤ_[p] (Set.range (X n)) :=
    abelianCover_mem_cuspClass_span_of_mem_closedNormalClosure (H n : Subgroup G) I
      (H n).isClosed (hHP n) x (hx n) hc ⟨z, hzH n⟩ hclose
  let projection (n : ℕ) : Additive (D n) →ₗ[ℤ_[p]] Additive A :=
    continuousHom_padicLinearMap p (hHP n) hApro
      (TopologicalAbelianization.map (ContinuousMonoidHom.subtype (H n : Subgroup G)))
  have hproj (n : ℕ) : projection n (Z n) = Additive.ofMul (f x) := congrArg Additive.ofMul hz
  have hprojX (n : ℕ) (t : S.X n) : projection n (X n t) = Additive.ofMul (f x) := by
    refine Quotient.inductionOn t ?_
    intro y
    change Additive.ofMul (f (y * x * y⁻¹)) = Additive.ofMul (f x)
    have hy : f (y * x * y⁻¹) = f x := by
      rw [map_mul, map_mul, map_inv, mul_comm (f y), mul_inv_cancel_right]
    exact congrArg Additive.ofMul hy
  let transition (i j : ℕ) (hij : i ≤ j) : Additive (D j) →ₗ[ℤ_[p]] Additive (D i) :=
    continuousHom_padicLinearMap p (hHP j) (hHP i) (TopologicalAbelianization.map
      ⟨Subgroup.inclusion (cuspPowerCover_antitone (p := p) hA C hij),
        continuous_subtype_val.subtype_mk _⟩)
  have htrans (i j : ℕ) (hij : i ≤ j) : transition i j hij (Z j) = Z i := rfl
  have htransX (i j : ℕ) (hij : i ≤ j) (t : S.X j) :
      transition i j hij (X j t) = X i (S.map hij t) :=
    congrArg Additive.ofMul (abelianCoverCuspClass_restriction
      (cuspPowerCover_antitone (p := p) hA C hij) x (hx j) hc t)
  let eH (n : ℕ) : (H n : Subgroup G) →ₜ* (H n : Subgroup G) :=
    ⟨(e.toMonoidHom.comp (H n : Subgroup G).subtype).codRestrict _
      (fun z => (hH n).le ⟨z, z.property, rfl⟩),
      (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let action (n : ℕ) : Module.End ℤ_[p] (Additive (D n)) :=
    continuousHom_padicLinearMap p (hHP n) (hHP n) (TopologicalAbelianization.map (eH n))
  have hactZ (n : ℕ) : action n (Z n) = (χ : ℤ_[p]) • Z n := by
    rw [hχ, Nat.cast_smul_eq_nsmul]
    change Additive.ofMul (TopologicalAbelianization.mk (H n : Subgroup G) (eH n ⟨z, hzH n⟩)) =
      Additive.ofMul ((TopologicalAbelianization.mk (H n : Subgroup G) ⟨z, hzH n⟩) ^ q)
    rw [← map_pow]
    exact congrArg (fun a => Additive.ofMul (TopologicalAbelianization.mk (H n : Subgroup G) a))
      (Subtype.ext hzq)
  have hactX (n : ℕ) (t : S.X n) : action n (X n t) = (χ : ℤ_[p]) • X n (m n t) := by
    rw [hχ, Nat.cast_smul_eq_nsmul]
    let Hn := (H n : Subgroup G)
    let hxc (i : G) (hi : i ∈ I) := (hc i hi).pow_right q
    have he := abelianCoverCuspClass_of_markedCover (H := Hn) (K := Hn) e a
      (hH n) hI x (x ^ q) (hx n) (Hn.pow_mem (hx n) q) hxq hc hxc t
    apply congrArg Additive.ofMul at he
    change action n (X n t) = Additive.ofMul
      (abelianCoverCuspClass Hn I (x ^ q) (Hn.pow_mem (hx n) q) hxc (m n t)) at he
    rw [he]
    generalize m n t = u
    refine Quotient.inductionOn u ?_
    intro y
    change Additive.ofMul (TopologicalAbelianization.mk Hn _) =
      Additive.ofMul ((TopologicalAbelianization.mk Hn _) ^ q)
    rw [← map_pow]
    apply congrArg (fun a => Additive.ofMul (TopologicalAbelianization.mk Hn a))
    exact Subtype.ext (by
      change y * x ^ q * y⁻¹ = (y * x * y⁻¹) ^ q
      exact map_pow (MulAut.conj y) x q)
  have hactZpow (n l : ℕ) : (action n ^ l) (Z n) = ((χ ^ l : ℤ_[p]ˣ) : ℤ_[p]) • Z n := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ, mul_apply_eq_comp, hactZ, map_smul, ih, smul_smul,
        pow_succ', Units.val_mul]
  have hactXpow (n l : ℕ) (t : S.X n) :
      (action n ^ l) (X n t) = ((χ ^ l : ℤ_[p]ˣ) : ℤ_[p]) • X n ((m n ^ l) t) := by
    induction l generalizing t with
    | zero => simp
    | succ l ih =>
      rw [pow_succ, mul_apply_eq_comp, hactX, map_smul, ih, smul_smul,
        pow_succ', Units.val_mul, pow_succ (m n)]
      rfl
  have hgen : Subgroup.closure ({g} : Set P) = ⊤ := (Subgroup.zpowers_eq_closure g).symm.trans hg
  obtain ⟨w, hw, hsum⟩ := exists_invariantCuspCoefficients_of_generating_cyclotomic_classes S
    (Additive.ofMul (f x)) hfree Z X (fun n => hind n (hx n)) hspan
    projection hproj hprojX transition htrans htransX {g} hgen
    (fun n _ => action n ^ k) (fun _ => χ ^ k)
    (fun n _ => hactZpow n k) (fun n d t => by
      have hd : d.val = g := d.property
      rw [hd, hgact]
      exact hactXpow n k t)
  exact exists_cusp_conjugate_of_invariant_powerCover_coefficients hG hA hmet I x z hz hc
    P horbit hequiv hx hzH w hw
    (fun u v hu hv => eq_of_finite_orbits_of_affine_intertwining (b ^ k) g E hE hlin hu hv)
    hsum

end AnabelianGeometry.CuspidalInertia
