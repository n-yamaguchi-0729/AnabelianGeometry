module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.CuspidalInertia.AbelianCoverCuspFiber
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspAffineCongruences
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspCoverFiberSystem
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationFunctoriality
public import Nyll.ProCGroups.ProC.Subgroups.Closed

/-! # Marked arithmetic conjugation is affine on the cusp fibre -/

@[expose] public section

open ProCGroups ProCGroups.Abelian ProCGroups.FiniteGeneration ProCGroups.ProC
open EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.CuspidalInertia

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Correcting the cusp subgroup by conjugation leaves its abelian line unchanged. -/
theorem cuspInertiaLine_map_eq
    (e : G ≃ₜ* G) (a : G) (I : Subgroup G)
    (hI : (I.map e.toMonoidHom).map (MulAut.conj a).toMonoidHom = I) :
    (I.map (TopologicalAbelianization.mk G)).map (TopologicalAbelianization.congr e).toMonoidHom =
      I.map (TopologicalAbelianization.mk G) := by
  let f := TopologicalAbelianization.mk G
  let eA := TopologicalAbelianization.congr e
  let c := (MulAut.conj a).toMonoidHom
  have hcomp : eA.toMonoidHom.comp f = f.comp e.toMonoidHom :=
    MonoidHom.ext (TopologicalAbelianization.congr_apply_mk e)
  have hc : f.comp c = f := by
    ext x
    change f (a * x * a⁻¹) = f x
    rw [map_mul, map_mul, map_inv, mul_comm (f a), mul_inv_cancel_right]
  calc
    (I.map f).map eA.toMonoidHom = I.map (eA.toMonoidHom.comp f) := Subgroup.map_map _ _ _
    _ = I.map (f.comp e.toMonoidHom) := congrArg (fun m => I.map m) hcomp
    _ = (I.map e.toMonoidHom).map f := (Subgroup.map_map I f e.toMonoidHom).symm
    _ = ((I.map e.toMonoidHom).map c).map f :=
      ((Subgroup.map_map (I.map e.toMonoidHom) f c).trans
        (congrArg (fun m => (I.map e.toMonoidHom).map m) hc)).symm
    _ = I.map f := congrArg (fun H => H.map f) hI

/-- A marked automorphism of the geometric group acts on the abelian cusp
fibre by the induced automorphism and translation by the marked lift. -/
noncomputable def cuspFiberAffineEquiv
    (e : G ≃ₜ* G) (a : G) (I : Subgroup G)
    (hI : (I.map e.toMonoidHom).map (MulAut.conj a).toMonoidHom = I) :
    let J := I.map (TopologicalAbelianization.mk G)
    Additive (TopologicalAbelianization G ⧸ J) ≃ᵃ[ℤ]
      Additive (TopologicalAbelianization G ⧸ J) := by
  intro J
  let f := TopologicalAbelianization.mk G
  let L := QuotientGroup.congr J J (TopologicalAbelianization.congr e).toMulEquiv
    (cuspInertiaLine_map_eq e a I hI)
  exact L.toAdditive.toIntLinearEquiv.toAffineEquiv.trans
    (AffineEquiv.constVAdd ℤ (Additive (TopologicalAbelianization G ⧸ J))
      (Additive.ofMul (QuotientGroup.mk' J (f a⁻¹))))

@[simp] theorem cuspFiberAffineEquiv_apply_mk
    (e : G ≃ₜ* G) (a : G) (I : Subgroup G)
    (hI : (I.map e.toMonoidHom).map (MulAut.conj a).toMonoidHom = I) (g : G) :
    let f := TopologicalAbelianization.mk G
    let q := QuotientGroup.mk' (I.map f)
    cuspFiberAffineEquiv e a I hI (Additive.ofMul (q (f g))) =
      Additive.ofMul (q (f (e g * a⁻¹))) := by
  intro f q
  let J := I.map f
  let L := QuotientGroup.congr J J (TopologicalAbelianization.congr e).toMulEquiv
    (cuspInertiaLine_map_eq e a I hI)
  change Additive.ofMul (q (f a⁻¹) * L (q (f g))) =
    Additive.ofMul (q (f (e g * a⁻¹)))
  have hL : L (q (f g)) = q (f (e g)) :=
    (QuotientGroup.congr_mk' J J (TopologicalAbelianization.congr e).toMulEquiv
      (cuspInertiaLine_map_eq e a I hI) (f g)).trans
      (congrArg q (TopologicalAbelianization.congr_apply_mk e g))
  rw [hL]
  apply congrArg Additive.ofMul
  rw [map_mul f, map_mul q, mul_comm]

/-- The linear part on the cusp fibre is the original quotient action on
the abelianization, at every iterate. -/
theorem cuspFiberAffineEquiv_linear_pow
    (e : G ≃ₜ* G) (a : G) (I : Subgroup G)
    (hI : (I.map e.toMonoidHom).map (MulAut.conj a).toMonoidHom = I) (n : ℕ) :
    let J := I.map (TopologicalAbelianization.mk G)
    let L := QuotientGroup.congr J J (TopologicalAbelianization.congr e).toMulEquiv
      (cuspInertiaLine_map_eq e a I hI)
    ∀ x : TopologicalAbelianization G ⧸ J,
      ((cuspFiberAffineEquiv e a I hI).linear ^ n) (Additive.ofMul x) =
        Additive.ofMul ((L ^ n) x) := by
  intro J L x
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ L]
    change ((cuspFiberAffineEquiv e a I hI).linear ^ n) (Additive.ofMul (L x)) =
      Additive.ofMul ((L ^ n) (L x))
    exact ih (L x)

variable [CompactSpace G] {p : ℕ} [Fact p.Prime]
variable (hA : TopologicallyFinitelyGenerated (TopologicalAbelianization G))
variable (C : ClosedSubgroup (TopologicalAbelianization G)) (I : Subgroup G)
variable (hC : (C : Subgroup _) ≤ I.map (TopologicalAbelianization.mk G))

/-- Reduction of the abelian cusp fibre to the marked finite power cover. -/
noncomputable def cuspFiberPowerProjection (n : ℕ) :
    Additive (TopologicalAbelianization G ⧸ I.map (TopologicalAbelianization.mk G)) →
      DoubleCoset.Quotient ((cuspPowerCover (p := p) hA C n : Subgroup G) : Set G) (I : Set G) :=
  let J := I.map (TopologicalAbelianization.mk G)
  let E := (cuspPowerCoverFiberEquiv (p := p) hA C I hC n).trans
    (cuspLinePowerQuotientEquiv J (p ^ n)).toEquiv
  fun v => E.symm (QuotientGroup.mk' _ v.toMul)

@[simp] theorem cuspFiberPowerProjection_mk (n : ℕ) (g : G) :
    let f := TopologicalAbelianization.mk G
    let q := QuotientGroup.mk' (I.map f)
    cuspFiberPowerProjection (p := p) hA C I hC n (Additive.ofMul (q (f g))) =
      DoubleCoset.mk (cuspPowerCover (p := p) hA C n) I g := by
  intro f q
  let J := I.map f
  let E := (cuspPowerCoverFiberEquiv (p := p) hA C I hC n).trans
    (cuspLinePowerQuotientEquiv J (p ^ n)).toEquiv
  change E.symm _ = _
  apply E.injective
  rw [E.apply_symm_apply]
  rfl

/-- The action at each finite stage is the reduction of the affine action
with the same marked representative. -/
theorem cuspFiberPowerProjection_affine (n : ℕ)
    (e : G ≃ₜ* G) (a : G)
    (hH : (cuspPowerCover (p := p) hA C n : Subgroup G).map e.toMonoidHom =
      (cuspPowerCover (p := p) hA C n : Subgroup G))
    (hI : (I.map e.toMonoidHom).map (MulAut.conj a).toMonoidHom = I)
    (v : Additive (TopologicalAbelianization G ⧸ I.map (TopologicalAbelianization.mk G))) :
    let H := (cuspPowerCover (p := p) hA C n : Subgroup G)
    cuspFiberPowerProjection (p := p) hA C I hC n (cuspFiberAffineEquiv e a I hI v) =
      markedCoverDoubleCosetEquiv e.toMulEquiv H H I I a hH hI
        (cuspFiberPowerProjection (p := p) hA C I hC n v) := by
  intro H
  let f := TopologicalAbelianization.mk G
  let q := QuotientGroup.mk' (I.map f)
  obtain ⟨g, hg⟩ := ((QuotientGroup.mk'_surjective _).comp
    (TopologicalAbelianization.surjective_mk G)) v.toMul
  have heq : Additive.ofMul (q (f g)) = v := congrArg Additive.ofMul hg
  rw [← heq, cuspFiberAffineEquiv_apply_mk, cuspFiberPowerProjection_mk,
    cuspFiberPowerProjection_mk, markedCoverDoubleCosetEquiv_mk]
  rfl

/-- Two cusp parameters reduce to the same label exactly when their
difference is a prime-power multiple. -/
theorem cuspFiberPowerProjection_eq_iff (n : ℕ)
    (x y : Additive (TopologicalAbelianization G ⧸ I.map (TopologicalAbelianization.mk G))) :
    cuspFiberPowerProjection (p := p) hA C I hC n x =
      cuspFiberPowerProjection (p := p) hA C I hC n y ↔
      ∃ z : Additive (TopologicalAbelianization G ⧸ I.map (TopologicalAbelianization.mk G)),
        x - y = (p ^ n) • z := by
  let B := TopologicalAbelianization G ⧸ I.map (TopologicalAbelianization.mk G)
  let P := (powMonoidHom (α := B) (p ^ n)).range
  let E := (cuspPowerCoverFiberEquiv (p := p) hA C I hC n).trans
    (cuspLinePowerQuotientEquiv (I.map (TopologicalAbelianization.mk G)) (p ^ n)).toEquiv
  change E.symm (QuotientGroup.mk' P x.toMul) = E.symm (QuotientGroup.mk' P y.toMul) ↔ _
  rw [E.symm.injective.eq_iff]
  change QuotientGroup.mk (s := P) x.toMul = QuotientGroup.mk (s := P) y.toMul ↔ _
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨Additive.ofMul z, (congrArg Additive.ofMul hz).symm⟩
  · rintro ⟨z, hz⟩
    exact ⟨z.toMul, (congrArg Additive.toMul hz).symm⟩

/-- The power reductions separate the full abelian cusp fibre. -/
theorem cuspFiberPowerProjection_injective_jointly
    [T2Space G] [TotallyDisconnectedSpace G]
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) (TopologicalAbelianization G))
    (hI : IsClosed (I.map (TopologicalAbelianization.mk G) : Set (TopologicalAbelianization G)))
    (x y : Additive (TopologicalAbelianization G ⧸ I.map (TopologicalAbelianization.mk G)))
    (hxy : ∀ n, cuspFiberPowerProjection (p := p) hA C I hC n x =
      cuspFiberPowerProjection (p := p) hA C I hC n y) : x = y := by
  let A := TopologicalAbelianization G
  let J := I.map (TopologicalAbelianization.mk G)
  let B := A ⧸ J
  let : IsClosed (J : Set A) := hI
  let : T2Space B := QuotientGroup.instT2Space (H := J)
  let : TotallyDisconnectedSpace A := ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  let q : A →ₜ* B := ⟨QuotientGroup.mk' J, QuotientGroup.continuous_mk⟩
  have hB := HasOpenNormalBasisInClass.of_surjective (FiniteGroupClass.pGroup_formation p)
    hG q (QuotientGroup.mk'_surjective J)
  apply Additive.toMul.injective
  apply hB.eq_of_forall_openNormalSubgroupInClass_quotient_eq
  intro V
  let M := (V.val : Subgroup B)
  let : Finite (B ⧸ M) := V.property.1
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp V.property.2
  obtain ⟨u, hu⟩ := (cuspFiberPowerProjection_eq_iff hA C I hC n x y).mp (hxy n)
  have hdu : x.toMul / y.toMul = u.toMul ^ (p ^ n) := congrArg Additive.toMul hu
  have hmem : x.toMul / y.toMul ∈ M := by
    apply (QuotientGroup.eq_one_iff (N := M) (x.toMul / y.toMul)).mp
    change QuotientGroup.mk' M (x.toMul / y.toMul) = 1
    rw [hdu, map_pow, ← hn]
    exact pow_card_eq_one'
  exact (QuotientGroup.eq_iff_div_mem (N := M)).mpr hmem

/-- The inverse limit of the actual power-cover labels is the abelian
cusp fibre, with projection given by the original reductions. -/
noncomputable def cuspFiberPowerLimitEquiv
    [T2Space G] [TotallyDisconnectedSpace G]
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) (TopologicalAbelianization G))
    (hI : IsClosed (I.map (TopologicalAbelianization.mk G) : Set (TopologicalAbelianization G))) :
    let U := cuspPowerCoverAbelian (p := p) hA C
    let hU := cuspPowerCoverAbelian_antitone (p := p) hA C
    Additive (TopologicalAbelianization G ⧸ I.map (TopologicalAbelianization.mk G)) ≃
      (abelianCoverCuspFiberSystem U hU I).inverseLimit := by
  intro U hU
  let S := abelianCoverCuspFiberSystem U hU I
  let B := Additive (TopologicalAbelianization G ⧸ I.map (TopologicalAbelianization.mk G))
  let q (n : ℕ) : B → S.X n := cuspFiberPowerProjection (p := p) hA C I hC n
  let f := TopologicalAbelianization.mk G
  let r := QuotientGroup.mk' (I.map f)
  have hcompat (x : B) : ∀ i j (hij : i ≤ j), S.map hij (q j x) = q i x := by
    obtain ⟨g, hg⟩ := ((QuotientGroup.mk'_surjective _).comp
      (TopologicalAbelianization.surjective_mk G)) x.toMul
    have heq : Additive.ofMul (r (f g)) = x := congrArg Additive.ofMul hg
    intro i j hij
    have hi := cuspFiberPowerProjection_mk (p := p) hA C I hC i g
    have hj := cuspFiberPowerProjection_mk (p := p) hA C I hC j g
    change q i (Additive.ofMul (r (f g))) = _ at hi
    change q j (Additive.ofMul (r (f g))) = _ at hj
    rw [← heq, hi, hj]
    rfl
  let m : B → S.inverseLimit := fun x => ⟨fun n => q n x, hcompat x⟩
  refine Equiv.ofBijective m ⟨?_, ?_⟩
  · intro x y h
    exact cuspFiberPowerProjection_injective_jointly hA C I hC hG hI x y
      (fun n => congrArg (fun t : S.inverseLimit => t.val n) h)
  · intro t
    obtain ⟨g, hg⟩ := exists_representative_of_compatible_abelianCoverCuspFibers U hU I t.val
      (fun n => t.property n (n + 1) (Nat.le_succ n))
    refine ⟨Additive.ofMul (r (f g)), Subtype.ext (funext fun n => ?_)⟩
    exact (cuspFiberPowerProjection_mk hA C I hC n g).trans (hg n)

include hC in
/-- The action of a marked lift that is trivial modulo the prime has
prime-power period on each actual finite cusp fibre. -/
theorem markedCuspFiber_primePower_period (n : ℕ)
    (e : G ≃ₜ* G) (a : G)
    (hH : (cuspPowerCover (p := p) hA C n : Subgroup G).map e.toMonoidHom =
      (cuspPowerCover (p := p) hA C n : Subgroup G))
    (hI : (I.map e.toMonoidHom).map (MulAut.conj a).toMonoidHom = I) :
    let H := (cuspPowerCover (p := p) hA C n : Subgroup G)
    let B := Additive (TopologicalAbelianization G ⧸ I.map (TopologicalAbelianization.mk G))
    let f := cuspFiberAffineEquiv e a I hI
    let m := markedCoverDoubleCosetEquiv e.toMulEquiv H H I I a hH hI
    (∀ x : B, ∃ y : B, f x - x = p • y) → m ^ (p ^ n) = 1 := by
  intro H B f m hmod
  let q := cuspFiberPowerProjection (p := p) hA C I hC n
  have hpow (k : ℕ) (x : B) : q ((f ^ k) x) = (m ^ k) (q x) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ f k, pow_succ m k]
      change q ((f ^ k) (f x)) = (m ^ k) (m (q x))
      rw [ih]
      exact congrArg (m ^ k) (cuspFiberPowerProjection_affine hA C I hC n e a hH hI x)
  have hq : Function.Surjective q := by
    intro t
    obtain ⟨g, rfl⟩ := Quotient.exists_rep t
    exact ⟨Additive.ofMul (QuotientGroup.mk' _ (TopologicalAbelianization.mk G g)),
      cuspFiberPowerProjection_mk hA C I hC n g⟩
  apply Equiv.ext
  intro t
  obtain ⟨x, rfl⟩ := hq t
  change (m ^ (p ^ n)) (q x) = q x
  rw [← hpow]
  apply (cuspFiberPowerProjection_eq_iff hA C I hC n _ _).mpr
  obtain ⟨y, hy⟩ := affine_primePower_iterate_sub_exists_nsmul f p hmod n x
  exact ⟨p • y, by rw [hy, pow_succ' p n, mul_nsmul]⟩

end AnabelianGeometry.CuspidalInertia
