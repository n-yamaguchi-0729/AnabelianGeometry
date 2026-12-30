/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.MonoidAlgebraConnected
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.Subalgebras
public import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
public import Nyll.SchemeTheory.LocalGeometry.ConnectedDomainStalks
public import Nyll.SchemeTheory.LocalGeometry.SmoothRegularStalks
public import Nyll.SchemeTheory.RingTheory.RegularLocal.RegularLocalDomain

import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.Localization.FractionRing
import Nyll.SchemeTheory.GroupSchemes.SplitTorusSmooth
import Nyll.SchemeTheory.RingTheory.Dimension.AffineDomain

/-!
# Group-like elements and torsion characters of Hopf algebras

Convolution characters trivial on group-like elements have no prime-to-characteristic
finite order. The character lattice of a connected smooth commutative Hopf algebra
is finite free, with rank bounded by its relative dimension.
-/

@[expose] public section

section

namespace HopfAlgebra

open Coalgebra WithConv
open scoped TensorProduct RingTheory.LinearMap

universe u v

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H]

omit [Coalgebra.IsCocomm k H] in
/-- A character of the convolution algebra represented by evaluation is group-like.
Tensor coordinates are the convolutions of the corresponding coordinate forms. -/
private theorem groupLike_of_evaluation (g : H) (χ : WithConv (H →ₗ[k] k) →ₐ[k] k)
    (ev : ∀ f, χ f = f g) : IsGroupLikeElem k g := by
  classical
  refine ⟨?_, ?_⟩
  · have unit := (ev 1).symm.trans (map_one χ)
    rwa [LinearMap.convOne_apply, Algebra.algebraMap_self_apply] at unit
  · let b := Module.Free.chooseBasis k H
    apply (b.tensorProduct b).repr.injective
    apply Finsupp.ext
    rintro ⟨i, j⟩
    let f := toConv (b.coord i)
    let h := toConv (b.coord j)
    have coordinate (z : H ⊗[k] H) : (b.tensorProduct b).repr z (i, j) =
        LinearMap.mul' k k (TensorProduct.map f.ofConv h.ofConv z) := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, add_apply, hx, hy]
      | tmul x y =>
        rw [Module.Basis.tensorProduct_repr_tmul_apply, TensorProduct.map_tmul,
          LinearMap.mul'_apply, smul_eq_mul, mul_comm]
        rfl
    rw [coordinate, coordinate, TensorProduct.map_tmul, LinearMap.mul'_apply]
    change (f * h) g = f g * h g
    rw [← ev, ← ev, ← ev, map_mul]

/-- A functional killing every right multiple of d at x belongs to a proper
ideal if d is nonzero at x. A maximal ideal above it has finite residue degree:
only the finitely many left factors of the coproduct of x matter. -/
private theorem separate [IsAlgClosed k] (x : H) (d : WithConv (H →ₗ[k] k)) (hd : d x ≠ 0) :
    ∃ g : H, IsGroupLikeElem k g ∧ ∀ a : WithConv (H →ₗ[k] k), a * d = 0 → a g = 0 := by
  classical
  let D := WithConv (H →ₗ[k] k)
  let lin := WithConv.linearEquiv k (H →ₗ[k] k)
  let eval := (Module.Dual.eval k H x).comp lin.toLinearMap
  let I : Ideal D :=
    { carrier := {a | ∀ b : D, eval (a * (b * d)) = 0}
      zero_mem' := fun b => by rw [zero_mul, map_zero]
      add_mem' := fun ha hb c => by rw [add_mul, map_add, ha c, hb c, add_zero]
      smul_mem' := fun r a ha b => by
        rw [smul_eq_mul, mul_comm r a, mul_assoc, ← mul_assoc r]
        exact ha _ }
  have proper : I ≠ ⊤ := by
    intro eq
    have h : (1 : D) ∈ I := (Ideal.eq_top_iff_one I).mp eq
    have z := h 1
    rw [one_mul, one_mul] at z
    exact hd z
  obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal I proper
  let : Field (D ⧸ M) := Ideal.Quotient.field M
  let q := Ideal.Quotient.mkₐ k M
  let t := ℛ k x
  let V := Submodule.span k (t.left '' (t.index : Set (H × H)))
  have : FiniteDimensional k V :=
    FiniteDimensional.span_of_finite k ((Finset.finite_toSet t.index).image t.left)
  obtain ⟨p, hp⟩ := V.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  let extend := lin.symm.toLinearMap.comp p.dualMap
  have recover (a : WithConv (H →ₗ[k] k)) : q (extend (a.ofConv.comp V.subtype)) = q a := by
    rw [← sub_eq_zero, ← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply le
    intro b
    let c : D := extend (a.ofConv.comp V.subtype) - a
    change (c * (b * d)) x = 0
    rw [t.convMul_apply]
    apply Finset.sum_eq_zero
    intro i hi
    let y : V := ⟨t.left i, Submodule.subset_span ⟨i, hi, rfl⟩⟩
    have zero : c (t.left i) = 0 := by
      change a (V.subtype (p (V.subtype y))) - a (V.subtype y) = 0
      rw [show p (V.subtype y) = y from LinearMap.congr_fun hp y, sub_self]
    rw [zero, zero_mul]
  have : Module.Finite k (D ⧸ M) := by
    apply Module.Finite.of_surjective (q.toLinearMap.comp extend)
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k M y
    exact ⟨a.ofConv.comp V.subtype, recover a⟩
  have : Module.IsTorsionFree k (D ⧸ M) :=
    Module.IsTorsionFree.of_smul_eq_zero fun a b h => (smul_eq_zero.mp h)
  let χ := (IsAlgClosed.lift : (D ⧸ M) →ₐ[k] k).comp q
  obtain ⟨g, hg⟩ := (Module.evalEquiv k V).surjective (χ.toLinearMap.comp extend)
  have ev (a : WithConv (H →ₗ[k] k)) : χ a = a g.val := by
    have eq : a g.val = χ (extend (a.ofConv.comp V.subtype)) :=
      LinearMap.congr_fun hg (a.ofConv.comp V.subtype)
    rw [eq, show χ (extend (a.ofConv.comp V.subtype)) = χ a from
      congrArg (IsAlgClosed.lift : (D ⧸ M) →ₐ[k] k) (recover a)]
  refine ⟨g.val, groupLike_of_evaluation g.val χ ev, ?_⟩
  intro a ha
  have mem : a ∈ I := by
    intro b
    rw [mul_left_comm, ha, mul_zero, map_zero]
  have zero : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (le mem)
  rw [← ev]
  unfold χ
  rw [AlgHom.comp_apply, zero, map_zero]

theorem withConv_algHom_eq_one_of_pow_eq_one_of_forall_isGroupLikeElem
    (k : Type u) [Field k] [IsAlgClosed k] (H : Type v) [CommRing H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H]
    (φ : WithConv (H →ₐ[k] k)) (m : ℕ) (hm : (m : k) ≠ 0) (hφ : φ ^ m = 1)
    (h1 : ∀ g : H, IsGroupLikeElem k g → φ g = 1) :
    φ = 1 := by
  let ψ := toConv φ.ofConv.toLinearMap
  have power : ψ ^ m = 1 := by
    unfold ψ
    rw [← AlgHom.toLinearMap_convPow, hφ, AlgHom.toLinearMap_convOne]
  have eq : ψ = 1 := by
    apply WithConv.ofConv_injective
    apply LinearMap.ext
    intro x
    by_contra ne
    obtain ⟨g, hg, kill⟩ := separate x (ψ - 1) (sub_ne_zero.mpr ne)
    have h := kill (∑ i ∈ Finset.range m, ψ ^ i) (by rw [geom_sum_mul, power, sub_self])
    let eval := (Module.Dual.eval k H g).comp (WithConv.linearEquiv k (H →ₗ[k] k)).toLinearMap
    have one (i : ℕ) : eval (ψ ^ i) = 1 := by
      induction i with
      | zero =>
        rw [pow_zero]
        change (1 : WithConv (H →ₗ[k] k)) g = 1
        rw [LinearMap.convOne_apply, hg.counit_eq_one, map_one]
      | succ i ih =>
        rw [pow_succ]
        change (ψ ^ i * ψ) g = 1
        rw [LinearMap.convMul_apply, hg.comul_eq_tmul_self, TensorProduct.map_tmul,
          LinearMap.mul'_apply]
        exact (congrArg₂ (· * ·) ih (h1 g hg)).trans (mul_one _)
    change eval (∑ i ∈ Finset.range m, ψ ^ i) = 0 at h
    simp only [map_sum, one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    exact hm h
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  exact fun x => LinearMap.congr_fun (congrArg WithConv.ofConv eq) x

end HopfAlgebra
end

section

namespace AddMonoidAlgebra

open WithConv

universe u v w

private def torsionCharacterEquiv {G : Type v} [Group G] (A : Type w) [CommMonoid A]
    (m : ℕ) : {χ : G →* A // χ ^ m = 1} ≃ (G →* rootsOfUnity m A) where
  toFun χ := χ.val.toHomUnits.codRestrict (rootsOfUnity m A) fun x ↦
    (mem_rootsOfUnity' m _).mpr (by
      rw [MonoidHom.coe_toHomUnits, ← MonoidHom.pow_apply, χ.property, MonoidHom.one_apply])
  invFun χ := ⟨((Units.coeHom A).comp (rootsOfUnity m A).subtype).comp χ, by
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.pow_apply, MonoidHom.one_apply]
    exact (mem_rootsOfUnity' m (χ x : Aˣ)).mp (χ x).property⟩
  left_inv _ := Subtype.ext (MonoidHom.ext fun _ ↦ rfl)
  right_inv _ := MonoidHom.ext fun _ ↦ Subtype.ext (Units.ext rfl)

private theorem natCard_torsionCharacter
    (M : Type v) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (A : Type w) [CommRing A] (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity A m] :
    Nat.card {χ : Multiplicative M →* A // χ ^ m = 1} = m ^ Module.finrank ℤ M := by
  let ι := Module.Free.ChooseBasisIndex ℤ M
  let b : Module.Basis ι ℤ M := Module.Free.chooseBasis ℤ M
  have : Fintype ι := inferInstance
  let U := rootsOfUnity m A
  let toLinear : (M →+ Additive U) ≃ (M →ₗ[ℤ] Additive U) :=
    { toFun := AddMonoidHom.toIntLinearMap
      invFun := LinearMap.toAddMonoidHom
      left_inv _ := AddMonoidHom.ext fun _ ↦ rfl
      right_inv _ := LinearMap.ext fun _ ↦ rfl }
  let coordinates : (Multiplicative M →* U) ≃ (ι → Additive U) :=
    MonoidHom.toAdditiveRight.trans (toLinear.trans (b.constr (M' := Additive U) ℤ).symm.toEquiv)
  have hcard : Nat.card (Additive U) = m := HasEnoughRootsOfUnity.natCard_rootsOfUnity A m
  rw [Nat.card_congr ((torsionCharacterEquiv A m).trans coordinates), Nat.card_pi,
    Finset.prod_const, Finset.card_univ, ← Module.finrank_eq_card_basis b, hcard]

/-- Convolution characters of order dividing `m` are determined by the corresponding roots of
unity on an integral basis of the group. -/
theorem natCard_withConv_algHom_pow_eq_one
    (k : Type u) [CommRing k] (M : Type v) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (A : Type w) [CommRing A] [Algebra k A]
    (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity A m] :
    Nat.card {φ : WithConv (AddMonoidAlgebra k M →ₐ[k] A) // φ ^ m = 1} =
      m ^ Module.finrank ℤ M := by
  let e := (AddMonoidAlgebra.liftMulEquiv (R := k) (M := M) (A := A)).symm
  let restrictTorsion :
      {φ : WithConv (AddMonoidAlgebra k M →ₐ[k] A) // φ ^ m = 1} ≃
        {χ : Multiplicative M →* A // χ ^ m = 1} :=
    e.toEquiv.subtypeEquiv fun φ ↦ by
      change φ ^ m = 1 ↔ e φ ^ m = 1
      rw [← map_pow, e.map_eq_one_iff]
  exact (Nat.card_congr restrictTorsion).trans (natCard_torsionCharacter M A m)

end AddMonoidAlgebra
end

section

open AlgebraicGeometry.GroupSchemes Polynomial

namespace AddMonoidAlgebra

universe u

/-- On an affine domain of finite type, inverting a nonzero coordinate preserves dimension
by invariance of transcendence degree. -/
private theorem dim_away (k A S : Type u) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [CommRing S] [IsDomain S] [Algebra A S]
    (x : A) (hx : x ≠ 0) [IsLocalization.Away x S] :
    ringKrullDim S = ringKrullDim A := by
  let : Algebra k S := ((algebraMap A S).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hx))
  have : Algebra.FiniteType A S :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers x) S
  have : Algebra.FiniteType k S :=
    Algebra.FiniteType.trans (R := k) (S := A) (A := S) inferInstance inferInstance
  have : Algebra.IsAlgebraic A S := IsLocalization.isAlgebraic S (Submonoid.powers x)
  have eq := trdeg_add_eq k A (A := S)
  rw [trdeg_eq_zero (R := A) (A := S), add_zero] at eq
  rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k S,
    Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k A, eq]

theorem ringKrullDim_pi_fin_int_eq (κ : Type*) [Field κ] (t : ℕ) :
    ringKrullDim (AddMonoidAlgebra κ (Fin t → ℤ)) = t := by
  induction t with
  | zero =>
    let e : AddMonoidAlgebra κ (Fin 0 → ℤ) ≃+* κ := AddMonoidAlgebra.uniqueRingEquiv (Fin 0 → ℤ)
    rw [ringKrullDim_eq_of_ringEquiv e, ringKrullDim_eq_zero_of_field]
    rfl
  | succ n ih =>
    let A := splitTorusAlgebra κ n
    have : Algebra.Smooth κ A := splitTorusAlgebra_smooth κ n
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing κ A
    have step := dim_away κ A[X] (LaurentPolynomial A) X X_ne_zero
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, show ringKrullDim A = n from ih] at step
    exact (ringKrullDim_eq_of_ringEquiv (splitTorusAlgebraSucc κ n).toRingEquiv).trans step

end AddMonoidAlgebra

end

section

namespace SchemeTheory.HopfGroupLike.CharacterLattice

open AlgebraicGeometry CategoryTheory Coalgebra

universe u

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- Characters in additive notation. -/
abbrev CharLat := Additive (GroupLike k H)

/-- The canonical bialgebra map, transported along the additive type tag. -/
noncomputable def φBialg : AddMonoidAlgebra k (CharLat k H) →ₐc[k] H :=
  (MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := H)).comp
    (MonoidAlgebra.toAdditiveBialgEquiv k k (GroupLike k H)).symm.toBialgHom

/-- The algebra map sending each character to its group-like element. -/
noncomputable abbrev φ := (φBialg k H).toAlgHom

variable {k H}

theorem φ_single (m : CharLat k H) (c : k) :
    φ k H (AddMonoidAlgebra.single m c) = c • m.toMul.val := by
  let e := MonoidAlgebra.toAdditiveBialgEquiv k k (GroupLike k H)
  have eq : e (MonoidAlgebra.single m.toMul c) = AddMonoidAlgebra.single m c :=
    MonoidAlgebra.toAdditiveBialgEquiv_single m.toMul c
  rw [← eq]
  change MonoidAlgebra.lift k H (GroupLike k H) (GroupLike.valMonoidHom k H)
    (e.symm (e (MonoidAlgebra.single m.toMul c))) = _
  rw [e.symm_apply_apply, MonoidAlgebra.lift_single]
  rfl

private theorem embedded : Function.Injective (φ k H) := by
  let e := MonoidAlgebra.toAdditiveBialgEquiv k k (GroupLike k H)
  have independent := linearIndep_groupLikeVal (R := k) (A := H)
  have expansion (a : AddMonoidAlgebra k (CharLat k H)) :
      φ k H a = Finsupp.linearCombination k (GroupLike.val (R := k) (A := H)) (e.symm a).coeff := by
    change MonoidAlgebra.lift k H (GroupLike k H) (GroupLike.valMonoidHom k H) (e.symm a) = _
    rw [MonoidAlgebra.lift_apply, Finsupp.linearCombination_apply]
    rfl
  intro a b eq
  rw [expansion, expansion] at eq
  exact e.symm.toEquiv.injective (MonoidAlgebra.coeff_injective (independent eq))

/-- A finitely generated augmentation ideal determines finitely many group
generators. In the quotient by their span all monomials become one. -/
private theorem finite_of_extension {H M : Type u} [CommRing H] [AddCommGroup M]
    [Algebra (AddMonoidAlgebra k M) H] [Module.FaithfullyFlat (AddMonoidAlgebra k M) H]
    [IsNoetherianRing H] : Module.Finite ℤ M := by
  classical
  let A := AddMonoidAlgebra k M
  let δ (m : M) : A := AddMonoidAlgebra.single m 1 - 1
  let d := fun m => algebraMap A H (δ m)
  have fg : (Ideal.span (Set.range d)).FG := IsNoetherian.noetherian _
  obtain ⟨s, sub, gen⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range d)).mp fg
  choose b hb using fun x : s => Set.mem_range.mp (sub x.property)
  let N := Submodule.span ℤ (Set.range b)
  let f := AddMonoidAlgebra.mapDomainBialgHom k N.mkQ.toAddMonoidHom
  let I := RingHom.ker f.toAlgHom.toRingHom
  have test (m : M) : δ m ∈ I ↔ m ∈ N := by
    change f (AddMonoidAlgebra.single m 1 - 1) = 0 ↔ _
    rw [map_sub, map_one, AddMonoidAlgebra.mapDomainBialgHom_single, sub_eq_zero,
      AddMonoidAlgebra.one_def]
    change AddMonoidAlgebra.single (N.mkQ m) (1 : k) = AddMonoidAlgebra.single 0 1 ↔ _
    constructor
    · intro h
      exact (Submodule.Quotient.mk_eq_zero N).mp
        ((Finsupp.single_left_inj one_ne_zero).mp (congrArg AddMonoidAlgebra.coeff h))
    · intro h
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr h]
  have bound : Ideal.span (Set.range d) ≤ I.map (algebraMap A H) := by
    rw [show Ideal.span (Set.range d) = Ideal.span (s : Set H) from gen]
    apply Ideal.span_le.mpr
    intro x hx
    let i : s := ⟨x, hx⟩
    change i.val ∈ _
    rw [← hb i]
    exact Ideal.mem_map_of_mem _ ((test _).mpr (Submodule.subset_span ⟨i, rfl⟩))
  have top : N = ⊤ := by
    apply top_unique
    intro m _
    apply (test m).mp
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := H) I]
    exact bound (Ideal.subset_span ⟨m, rfl⟩)
  have fgN : N.FG := Submodule.fg_span (Set.finite_range b)
  exact ⟨top ▸ fgN⟩

/-- Over a domain the counit is injective on the finite subalgebra generated
by a torsion element. A group-like element there must equal one. -/
private theorem unique_roots [IsDomain H] : IsMulTorsionFree (GroupLike k H) := by
  refine ⟨fun n hn a b _ eq => ?_⟩
  let g := a * b⁻¹
  have power : g ^ n = 1 := by
    change a ^ n = b ^ n at eq
    unfold g
    rw [mul_pow, eq, ← mul_pow, mul_inv_cancel, one_pow]
  have hg : _root_.IsIntegral k g.val := by
    apply _root_.IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
    rw [← GroupLike.val_pow, power]
    exact isIntegral_one
  let S := Algebra.adjoin k ({g.val} : Set H)
  have : Module.Finite k S := Algebra.finite_adjoin_simple_of_isIntegral hg
  have : Algebra.IsIntegral k S := Algebra.IsIntegral.of_finite k S
  let : Field S := (isField_of_isIntegral_of_isField' (Field.toIsField k) : IsField S).toField
  let ε := (Bialgebra.counitAlgHom k H).comp S.val
  let x : S := ⟨g.val, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have h : x = 1 := ε.injective (g.isGroupLikeElem_val.counit_eq_one.trans (map_one ε).symm)
  exact mul_inv_eq_one.mp (show g = 1 from GroupLike.ext (congrArg Subtype.val h))

private theorem lattice [Algebra.FiniteType k H] [IsDomain H] :
    Module.Free ℤ (CharLat k H) ∧ Module.Finite ℤ (CharLat k H) ∧
      (Module.finrank ℤ (CharLat k H) : WithBot ℕ∞) ≤ ringKrullDim H := by
  let A := AddMonoidAlgebra k (CharLat k H)
  let : Algebra A H := (φ k H).toRingHom.toAlgebra
  have : Module.FaithfullyFlat A H := by
    obtain ⟨delta, antipode⟩ :=
      SchemeTheory.HopfSubalgebras.FaithfulFlatness.Descent.stable_image (φBialg k H)
    have ff := HopfAlgebra.faithfullyFlat_subalgebra_of_comul_mem_span_of_antipode_mem
      (φ k H).range delta antipode
    let e := (AlgEquiv.ofInjective (φ k H) embedded).toRingEquiv
    apply RingHom.faithfullyFlat_algebraMap_iff.mp
    have map : algebraMap A H = (algebraMap ↥(φ k H).range H).comp e.toRingHom :=
      RingHom.ext fun _ => rfl
    rw [map]
    exact RingHom.FaithfullyFlat.respectsIso.2 _ e (RingHom.faithfullyFlat_algebraMap_iff.mpr ff)
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have fin : Module.Finite ℤ (CharLat k H) := finite_of_extension (k := k) (H := H)
  have : IsMulTorsionFree (GroupLike k H) := unique_roots
  have : HasUniqueRoots (GroupLike k H) :=
    ⟨fun _ hn a b eq => eq_of_pow_eq_pow_of_commute hn (Commute.all a b) eq⟩
  have free : Module.Free ℤ (CharLat k H) := Module.free_of_finite_type_torsion_free'
  refine ⟨free, fin, ?_⟩
  let e := AddMonoidAlgebra.domCongr k k (Module.finBasis ℤ (CharLat k H)).equivFun.toAddEquiv
  apply le_trans _ (Module.FaithfullyFlat.ringKrullDim_le A H)
  exact ((ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans
    (AddMonoidAlgebra.ringKrullDim_pi_fin_int_eq k _)).ge

end SchemeTheory.HopfGroupLike.CharacterLattice

open SchemeTheory.HopfGroupLike.CharacterLattice AlgebraicGeometry CategoryTheory Coalgebra

namespace HopfAlgebra

universe u

theorem free_and_finite_and_finrank_groupLike_le_of_locally_isStandardSmoothOfRelativeDimension
    (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
    [ConnectedSpace (PrimeSpectrum H)] (h : ℕ)
    (hsm : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension h) (algebraMap k H)) :
    Module.Free ℤ (Additive (GroupLike k H)) ∧ Module.Finite ℤ (Additive (GroupLike k H)) ∧
      Module.finrank ℤ (Additive (GroupLike k H)) ≤ h := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k H))
  have : SmoothOfRelativeDimension h f :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension h)).mpr hsm
  have : Smooth f := SmoothOfRelativeDimension.smooth h f
  have : Algebra.FiniteType k H := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (inferInstance : LocallyOfFiniteType f))
  have : IsLocallyNoetherian (Spec (.of H)) := LocallyOfFiniteType.isLocallyNoetherian f
  have : ConnectedSpace (Spec (.of H)) := (inferInstance : ConnectedSpace (PrimeSpectrum H))
  have : IsDomain H := by
    apply (affine_isIntegral_iff (.of H)).mp
    apply isIntegral_of_connected_of_isDomain_stalk
    intro x
    have : IsRegularLocalRing ((Spec (.of H)).presheaf.stalk x) :=
      Smooth.isRegularLocalRing_stalk_over_spec f x
    exact IsRegularLocalRing.isDomain _
  obtain ⟨free, fin, bound⟩ := lattice (k := k) (H := H)
  refine ⟨free, fin, ?_⟩
  have dim := SmoothOfRelativeDimension.topologicalKrullDim_le f h
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at bound
  exact_mod_cast bound.trans dim

end HopfAlgebra
end
