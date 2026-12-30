/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwist
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModule

public import Nyll.SchemeTheory.HomologicalAlgebra.LinearCochainEquiv
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Laurent coordinates on the shifted rank-one module

On any finite set of exponents one translation suffices to make every
entry nonnegative. Translation is injective, so the translated vectors
are a subfamily of the polynomial basis. Conversely one can translate
each monomial of the homogeneous numerator back by the denominator.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_nonempty_HEquiv_FD

universe u

noncomputable section

open Finset Function MvPolynomial

namespace ProjSpaceCech
open _root_.ProjSpaceCech

section Bridge

variable {R : Type u} [CommRing R] {n : ℕ}
variable (d₀ : ℤ)

open scoped _root_.ProjSpaceCech.GradedModule

/-- The product of coordinate variables with the prescribed nonnegative exponents. -/
def GradedModule.Xprod (e : Fin (n + 1) → ℕ) : MvPolynomial (Fin (n + 1)) R :=
  ∏ j, X j ^ e j

theorem GradedModule.Xprod_mem_freeGrade (e : Fin (n + 1) → ℕ) {d : ℤ}
    (hd : d = ∑ j, (e j : ℤ)) :
    (GradedModule.Xprod (R := R) e) ∈ GradedModule.freeGrade R n d := by
  rw [hd]; exact GradedModule.prod_X_pow_mem_freeGrade e

/--
The homogeneous fraction representing the specified Laurent monomial in the shifted free module.
-/
def GradedModule.twistFrac {I : Finset (Fin (n + 1))}
    (b : Twist.Mon n d₀ I) : GradedModule.Frac (GradedModule.FD R n d₀) I where
  denExp j := (- b.val j).toNat
  hden j hj := by
    have := b.property.2 j hj
    omega
  num := GradedModule.Xprod (fun j => (b.val j).toNat)
  hnum := by
    apply GradedModule.Xprod_mem_freeGrade
    calc
      _ = ∑ j, (((-b.val j).toNat : ℤ) + b.val j) := by
        rw [Finset.sum_add_distrib, b.property.1]
      _ = _ := Finset.sum_congr rfl fun j _ => by omega

/-- The linear map from monomial twist sections to homogeneous fraction sections. -/
def GradedModule.twistToGradSec (I : Finset (Fin (n + 1))) :
    Twist.Sec R n d₀ I →ₗ[R] GradedModule.sec (GradedModule.FD R n d₀) I :=
  Finsupp.linearCombination R
    (fun b => GradedModule.sec.mk _ I (GradedModule.twistFrac d₀ b))

theorem GradedModule.twistToGradSec_single (I : Finset (Fin (n + 1)))
    (b : Twist.Mon n d₀ I) (r : R) :
    GradedModule.twistToGradSec d₀ I (Finsupp.single b r)
      = r • GradedModule.sec.mk _ I (GradedModule.twistFrac d₀ b) := by
  rw [GradedModule.twistToGradSec, Finsupp.linearCombination_single]

theorem GradedModule.twistToGradSec_incl {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J) :
    (GradedModule.secIncl (GradedModule.FD R n d₀) hIJ).comp
        (GradedModule.twistToGradSec d₀ I)
      = (GradedModule.twistToGradSec d₀ J).comp
          (Finsupp.lmapDomain R R (Twist.Mon.incl n d₀ hIJ)) := by
  refine Finsupp.lhom_ext fun b r => ?_
  simp only [LinearMap.comp_apply, GradedModule.twistToGradSec_single, map_smul,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  refine congrArg (r • ·) ?_
  rw [GradedModule.secIncl_mk]
  rfl

private theorem monomial_one (e : Fin (n + 1) →₀ ℕ) :
    MvPolynomial.monomial e (1 : R) = GradedModule.Xprod (fun j => e j) := by
  unfold GradedModule.Xprod
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_one, one_mul]

theorem GradedModule.sec_mk_Xprod_eq_twistFrac (I : Finset (Fin (n + 1)))
    (a e : Fin (n + 1) → ℕ) (ha : ∀ j ∉ I, a j = 0)
    (hdeg : (GradedModule.Xprod (R := R) e) ∈ (GradedModule.FD R n d₀).grade (∑ j, (a j : ℤ)))
    (b : Twist.Mon n d₀ I) (hb : ∀ j, b.val j = (e j : ℤ) - (a j : ℤ)) :
    GradedModule.sec.mk (GradedModule.FD R n d₀) I ⟨a, ha, GradedModule.Xprod e, hdeg⟩
      = GradedModule.sec.mk _ I (GradedModule.twistFrac d₀ b) := by
  apply (GradedModule.sec_mk_eq _ I).mpr
  refine ⟨0, fun _ _ => rfl, ?_⟩
  simp only [zero_add]
  change GradedModule.monMul (GradedModule.free R n) (fun j => (-b.val j).toNat)
      (GradedModule.Xprod e) = GradedModule.monMul (GradedModule.free R n) a
      (GradedModule.Xprod (fun j => (b.val j).toNat))
  rw [GradedModule.free_monMul_apply, GradedModule.free_monMul_apply]
  unfold GradedModule.Xprod
  erw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr (M := MvPolynomial (Fin (n + 1)) R) rfl fun j _ => ?_
  dsimp only
  rw [← pow_add, ← pow_add, hb]
  exact congrArg (fun m : ℕ => (X j : MvPolynomial _ R) ^ m) (by omega)

theorem GradedModule.secMkAt_FD_injective (I : Finset (Fin (n + 1)))
    (a : Fin (n + 1) → ℕ) (ha : ∀ j ∉ I, a j = 0) :
    Function.Injective (GradedModule.secMkAt (GradedModule.FD R n d₀) I a ha) := by
  intro x y h
  change GradedModule.sec.mk (GradedModule.FD R n d₀) I ⟨a, ha, x.val, x.property⟩ =
    GradedModule.sec.mk _ I ⟨a, ha, y.val, y.property⟩ at h
  obtain ⟨c, _, hc⟩ := (GradedModule.sec_mk_eq _ I).mp h
  exact Subtype.ext (GradedModule.free_monMul_injective (R := R) (n := n) (c + a) hc)

private theorem independentOn (I : Finset (Fin (n + 1))) (s : Finset (Twist.Mon n d₀ I)) :
    LinearIndependent R (fun b : ↥s => GradedModule.sec.mk (GradedModule.FD R n d₀) I
      (GradedModule.twistFrac d₀ b.val)) := by
  let a : Fin (n + 1) → ℕ := fun j => ∑ b ∈ s, (-b.val j).toNat
  have ha : ∀ j ∉ I, a j = 0 := fun j hj =>
    Finset.sum_eq_zero fun b _ => (GradedModule.twistFrac (R := R) d₀ b).hden j hj
  let e : ↥s → (Fin (n + 1) →₀ ℕ) := fun b =>
    Finsupp.equivFunOnFinite.symm fun j => ((a j : ℤ) + b.val.val j).toNat
  have translate (b : ↥s) (j) : (e b j : ℤ) = (a j : ℤ) + b.val.val j := by
    have bound : (-b.val.val j).toNat ≤ a j :=
      Finset.single_le_sum (f := fun t : Twist.Mon n d₀ I => (-t.val j).toNat)
        (fun _ _ => Nat.zero_le _) b.property
    change (((a j : ℤ) + b.val.val j).toNat : ℤ) = _
    omega
  have inj : Function.Injective e := by
    intro x y h
    refine Subtype.ext (Subtype.ext (funext fun j => ?_))
    exact add_left_cancel ((translate x j).symm.trans
      ((congrArg (fun v : Fin (n + 1) →₀ ℕ => (v j : ℤ)) h).trans (translate y j)))
  let D := GradedModule.FD R n d₀
  let P := D.grade (∑ j, (a j : ℤ))
  have mem (b : ↥s) : GradedModule.Xprod (R := R) (fun j => e b j) ∈ P := by
    refine GradedModule.Xprod_mem_freeGrade (d := (∑ j, (a j : ℤ)) + d₀) _ ?_
    simp only [translate, Finset.sum_add_distrib, b.val.property.1]
  let v : ↥s → P := fun b => ⟨GradedModule.Xprod (fun j => e b j), mem b⟩
  have li : LinearIndependent R v := by
    apply LinearIndependent.of_comp P.subtype
    have h : P.subtype ∘ v = (fun m => MvPolynomial.monomial m (1 : R)) ∘ e :=
      funext fun b => (monomial_one (e b)).symm
    rw [h]
    exact (MvPolynomial.basisMonomials (Fin (n + 1)) R).linearIndependent.comp e inj
  have eq : GradedModule.secMkAt D I a ha ∘ v =
      fun b : ↥s => GradedModule.sec.mk D I (GradedModule.twistFrac d₀ b.val) :=
    funext fun b => GradedModule.sec_mk_Xprod_eq_twistFrac d₀ I a _ ha (mem b) b.val
      fun j => by rw [translate]; omega
  rw [← eq]
  exact li.map' _ (LinearMap.ker_eq_bot.mpr (GradedModule.secMkAt_FD_injective d₀ I a ha))

theorem GradedModule.twistToGradSec_injective (I : Finset (Fin (n + 1))) :
    Function.Injective (GradedModule.twistToGradSec (R := R) (n := n) d₀ I) := by
  unfold GradedModule.twistToGradSec
  apply linearIndependent_iff_injective_finsuppLinearCombination.mp
  refine linearIndependent_iff'.mpr fun s g hg b hb => ?_
  exact linearIndependent_iff'.mp (independentOn (R := R) d₀ I s) s.attach
    (fun t => g t.val) (by rw [← Finset.sum_attach] at hg; exact hg) ⟨b, hb⟩ (Finset.mem_attach _ _)

private theorem supportDegree {k : ℤ} {m : MvPolynomial (Fin (n + 1)) R}
    (hm : m ∈ GradedModule.freeGrade R n k) (e : ↥m.support) :
    k = ∑ j, (e.val j : ℤ) := by
  have ne := MvPolynomial.mem_support_iff.mp e.property
  unfold GradedModule.freeGrade at hm
  split at hm
  next hk =>
    have hom := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hm
    have deg : e.val.degree = k.toNat := by
      by_contra bad
      exact ne (hom.coeff_eq_zero bad)
    calc
      k = (e.val.degree : ℤ) := by rw [deg, Int.toNat_of_nonneg hk]
      _ = _ := by
        rw [Finsupp.degree_apply, Nat.cast_sum]
        exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
          rw [Finsupp.notMem_support_iff.mp hj, Nat.cast_zero]
  next =>
    have zero : m = 0 := hm
    exact (ne (congrArg (fun z : MvPolynomial (Fin (n + 1)) R => z.coeff e.val) zero)).elim

theorem GradedModule.twistToGradSec_surjective (I : Finset (Fin (n + 1))) :
    Function.Surjective (GradedModule.twistToGradSec (R := R) (n := n) d₀ I) := by
  rintro ⟨⟨a, ha, m, hm⟩⟩
  let D := GradedModule.FD R n d₀
  let k : ℤ := ∑ j, (a j : ℤ)
  change MvPolynomial (Fin (n + 1)) R at m
  have deg (e : ↥m.support) : k + d₀ = ∑ j, (e.val j : ℤ) :=
    supportDegree (k := k + d₀) (m := m) hm e
  let b : ↥m.support → Twist.Mon n d₀ I := fun e =>
    ⟨fun j => (e.val j : ℤ) - a j, by rw [Finset.sum_sub_distrib, ← deg]; unfold k; omega,
      fun j hj => by dsimp only; rw [ha j hj]; omega⟩
  let v : ↥m.support → D.grade k := fun e =>
    ⟨GradedModule.Xprod (fun j => e.val j), GradedModule.Xprod_mem_freeGrade _ (deg e)⟩
  have expand : (∑ e ∈ m.support.attach, m.coeff e.val • v e) = (⟨m, hm⟩ : D.grade k) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, SetLike.val_smul]
    change (∑ e ∈ m.support.attach, m.coeff e.val •
      GradedModule.Xprod (fun j => e.val j)) = m
    conv_rhs => rw [m.as_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← monomial_one (R := R) e.val, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  refine ⟨∑ e ∈ m.support.attach, Finsupp.single (b e) (m.coeff e.val), ?_⟩
  change _ = GradedModule.secMkAt D I a ha ⟨m, hm⟩
  rw [← expand, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [GradedModule.twistToGradSec_single, map_smul]
  exact congrArg (m.coeff e.val • ·)
    (GradedModule.sec_mk_Xprod_eq_twistFrac d₀ I a (fun j => e.val j) ha (v e).property
      (b e) (fun _ => rfl)).symm

/--
The equivalence between twist sections and fraction sections of the shifted free graded module.
-/
def GradedModule.secTwistEquiv (I : Finset (Fin (n + 1))) :
    Twist.Sec R n d₀ I ≃ₗ[R] GradedModule.sec (GradedModule.FD R n d₀) I :=
  LinearEquiv.ofBijective (GradedModule.twistToGradSec d₀ I)
    ⟨GradedModule.twistToGradSec_injective d₀ I,
      GradedModule.twistToGradSec_surjective d₀ I⟩

/-- The componentwise equivalence between twist cochains and shifted free module cochains. -/
def GradedModule.cochainTwistEquiv (i : ℕ) :
    Twist.cochain R n d₀ i
      ≃ₗ[R] GradedModule.cochain (GradedModule.FD R n d₀) i :=
  LinearEquiv.piCongrRight (fun s => GradedModule.secTwistEquiv d₀ (Idx.img n s))

theorem GradedModule.cochainTwistEquiv_comm (i : ℕ) :
    (GradedModule.d (GradedModule.FD R n d₀) i).comp
        (GradedModule.cochainTwistEquiv (R := R) (n := n) d₀ i).toLinearMap
      = (GradedModule.cochainTwistEquiv (R := R) (n := n) d₀ (i + 1)).toLinearMap.comp
          (Twist.d R n d₀ i) := by
  apply LinearMap.ext
  intro c
  funext s
  let f := GradedModule.twistToGradSec (R := R) d₀ (Idx.img n s)
  change GradedModule.d (GradedModule.FD R n d₀) i (GradedModule.cochainTwistEquiv d₀ i c) s =
    f (Twist.d R n d₀ i c s)
  rw [GradedModule.d_apply, Twist.d_apply]
  simp only [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
  apply mapSignedFaces
  intro j
  exact LinearMap.congr_fun
    (GradedModule.twistToGradSec_incl d₀ (Idx.img_face_subset n s j)) (c (Idx.face n s j))

theorem GradedModule.cochainTwistEquiv_ker (k : ℕ) :
    (LinearMap.ker (Twist.d R n d₀ k)).map
        (GradedModule.cochainTwistEquiv (R := R) (n := n) d₀ k).toLinearMap
      = LinearMap.ker (GradedModule.d (GradedModule.FD R n d₀) k) :=
  LinearEquiv.cochain_map_ker (Twist.d R n d₀) (GradedModule.d (GradedModule.FD R n d₀))
    (GradedModule.cochainTwistEquiv d₀)
    (fun q => LinearMap.congr_fun (GradedModule.cochainTwistEquiv_comm d₀ q).symm) k

/-- The cohomology equivalence induced by the compatible twist cochain equivalences. -/
def GradedModule.HTwistEquiv (i : ℕ) :
    Twist.H R n d₀ i ≃ₗ[R] GradedModule.H (GradedModule.FD R n d₀) i := by
  let E := GradedModule.cochainTwistEquiv (R := R) (n := n) d₀
  have comm := fun q => LinearMap.congr_fun
    (GradedModule.cochainTwistEquiv_comm (R := R) (n := n) d₀ q).symm
  cases i with
  | zero =>
    exact LinearEquiv.cochainKernelEquiv (Twist.d R n d₀)
      (GradedModule.d (GradedModule.FD R n d₀)) E comm 0
  | succ j =>
    exact LinearEquiv.cochainQuotientEquiv (Twist.d R n d₀)
      (GradedModule.d (GradedModule.FD R n d₀)) E comm j

end Bridge

end ProjSpaceCech

theorem _root_.ProjSpaceCech.GradedModule.nonempty_HEquiv_FD (R : Type u) [CommRing R] (n : ℕ) (d₀
    : ℤ) (i : ℕ) :
    Nonempty (ProjSpaceCech.Twist.H R n d₀ i ≃ₗ[R] ProjSpaceCech.GradedModule.H
      (ProjSpaceCech.GradedModule.FD R n d₀) i) :=
  ⟨ProjSpaceCech.GradedModule.HTwistEquiv (R := R) (n := n) d₀ i⟩

end
end AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_nonempty_HEquiv_FD
end ProofImplementation
