/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.Ring
public import StacksCore.RingTheory.Nakayama
public import StacksFrontier.RingTheory.Module.Projective.NilpotentIdeal
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.Basic
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.Quotients
public import Nyll.SchemeTheory.LocalGeometry.Points

/-!
# Flatness and freeness of Hopf subalgebras

Use the quotient torsor isomorphism to descend faithful flatness, prove surjectivity on
spectra over an algebraically closed field, and lift quotient bases through nilpotent ideals.
-/

@[expose] public section

section

namespace SchemeTheory.HopfSubalgebras

open scoped TensorProduct
open HopfAlgebra WithConv
open AbelianVarieties.NOSProofs.SubalgebraTensorQuotients
open TensorTorsor

universe u v

/-- The tensor of a tower inclusion with an identity is the base change of that
inclusion along the first tensor factor. -/
theorem tensor_extension_iff (R : Type u) (A B D : Type v) [CommRing R] [CommRing A]
    [CommRing B] [CommRing D] [Algebra R A] [Algebra R B] [Algebra A B] [Algebra R D]
    [IsScalarTower R A B] :
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B)
      (AlgHom.id R D)).toRingHom.FaithfullyFlat ↔
    Module.FaithfullyFlat (A ⊗[R] D) ((A ⊗[R] D) ⊗[A] B) := by
  let S := A ⊗[R] D
  let e := ((Algebra.TensorProduct.comm A S B).trans
    (Algebra.TensorProduct.cancelBaseChange R A A B D)).toRingEquiv
  let f := (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (AlgHom.id R D)).toRingHom
  have factor : f = e.toRingHom.comp (algebraMap S (S ⊗[A] B)) := by
    apply RingHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a d =>
      change (algebraMap A B a) ⊗ₜ[R] d = e ((a ⊗ₜ[R] d) ⊗ₜ[A] (1 : B))
      simp only [e, AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply,
        Algebra.TensorProduct.comm_tmul]
      erw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  change f.FaithfullyFlat ↔ _
  rw [factor, ← RingHom.faithfullyFlat_algebraMap_iff]
  refine ⟨fun h => ?_, RingHom.FaithfullyFlat.respectsIso.1 _ e⟩
  have cancel : e.symm.toRingHom.comp (e.toRingHom.comp (algebraMap S (S ⊗[A] B))) =
      algebraMap S (S ⊗[A] B) := RingHom.ext fun _ => e.symm_apply_apply _
  rw [← cancel]
  exact RingHom.FaithfullyFlat.respectsIso.1 _ e.symm h

variable {k : Type u} [Field k]

private theorem ff_image {A B : Type v} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (hf : Function.Injective f) :
    f.toRingHom.FaithfullyFlat ↔ Module.FaithfullyFlat ↥f.range B := by
  let e := (AlgEquiv.ofInjective f hf).toRingEquiv
  have eq : (algebraMap ↥f.range B).comp e.toRingHom = f.toRingHom :=
    RingHom.ext fun x => AlgEquiv.ofInjective_apply f hf x
  rw [← eq, ← RingHom.faithfullyFlat_algebraMap_iff]
  refine ⟨fun h => ?_, RingHom.FaithfullyFlat.respectsIso.2 _ e⟩
  have cancel : ((algebraMap ↥f.range B).comp e.toRingHom).comp e.symm.toRingHom =
      algebraMap ↥f.range B :=
        RingHom.ext fun x => congrArg (algebraMap ↥f.range B) (e.apply_symm_apply x)
  rw [← cancel]
  exact RingHom.FaithfullyFlat.respectsIso.2 _ e.symm h

/-- Left translation by a point valued in S preserves the condition of being
S-valued on K. The other inclusion follows by translating by the inverse. -/
private theorem translated_mem {H D : Type v} [CommRing H] [HopfAlgebra k H] [CommRing D]
    [Algebra k D] (K : Subalgebra k H)
    (stable : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (S : Subalgebra k D) (p q : WithConv (H →ₐ[k] D)) (hp : ∀ x, p x ∈ S) :
    (∀ x ∈ K, (p * q) x ∈ S) ↔ ∀ x ∈ K, q x ∈ S := by
  have closed (a b : WithConv (H →ₐ[k] D)) (ha : ∀ x, a x ∈ S) (hb : ∀ x ∈ K, b x ∈ S)
      (x : H) (hx : x ∈ K) : (a * b) x ∈ S := by
    let m := Algebra.TensorProduct.lift a.ofConv b.ofConv (fun _ _ => Commute.all _ _)
    have le : Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b} ≤
        (S.comap m).toSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y, _, z, hz, rfl⟩
      change m (y ⊗ₜ[k] z) ∈ S
      simp only [m, Algebra.TensorProduct.lift_tmul]
      exact S.mul_mem (ha y) (hb z hz)
    rw [AlgHom.convMul_apply]
    exact le (stable x hx)
  refine ⟨fun h => ?_, closed p q hp⟩
  let F := extendPoint (H := H) p.ofConv
  let e := toConv (AlgHom.id k H)
  have cancel : F e⁻¹ * p = 1 := by
    change F e⁻¹ * F e = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  have inv := closed (F e⁻¹) (p * q) (fun x => hp (e⁻¹ x)) h
  rw [← mul_assoc, cancel, one_mul] at inv
  exact inv

theorem _root_.HopfAlgebra.faithfullyFlat_map_toAlgHom_tensor_of_free_map_of_ker_eq_span
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K' K : Subalgebra k H) [Algebra ↥K' ↥K] [IsScalarTower ↥K' ↥K H]
    (hΔ' : ∀ x ∈ K', Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b})
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    [Module.Flat ↥K' H]
    (Hb : Type v) [CommRing Hb] [Algebra k Hb] (π : H →ₐ[k] Hb) (hπ : Function.Surjective π)
    (hker : RingHom.ker π.toRingHom = Ideal.span {x : H | x ∈ K' ∧ Coalgebra.counit (R := k) x = 0})
    [Module.Free ↥(K.map π) Hb] :
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ↥K' ↥K H) (AlgHom.id ↥K'
      H)).toRingHom.FaithfullyFlat := by
  have heq : J K' = RingHom.ker π.toRingHom := hker.symm
  let e : Q K' ≃ₐ[k] Hb := (Ideal.quotientEquivAlgOfEq k heq).trans
    (Ideal.quotientKerAlgEquivOfSurjective hπ)
  have he (x : H) : e (TensorTorsor.π K' x) = π x := by
    exact Ideal.quotientKerAlgEquivOfSurjective_apply hπ x
  have : Nontrivial (Q K') := by
    have le : J K' ≤ RingHom.ker (Bialgebra.counitAlgHom k H).toRingHom :=
      Ideal.span_le.mpr fun _ hx => hx.2
    exact Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (RingHom.ker_ne_top _) le)
  have : Nontrivial Hb := e.injective.nontrivial
  let D := Hb ⊗[k] H
  let r : C K' ≃ₐ[k] D := (Algebra.TensorProduct.comm k H (Q K')).trans
    (Algebra.TensorProduct.congr e (AlgEquiv.refl : H ≃ₐ[k] H))
  let changeTarget := ((Algebra.TensorProduct.comm ↥K' H H).restrictScalars k).trans
    (((βEquiv K' hΔ').restrictScalars k).trans r)
  let p := toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] D)
  let q := toConv ((Algebra.TensorProduct.includeLeft : Hb →ₐ[k] D).comp π)
  have hp (x : H) : p x = (1 : Hb) ⊗ₜ[k] x := rfl
  have hq (x : H) : q x = π x ⊗ₜ[k] (1 : H) := rfl
  have : IsScalarTower k ↥K' ↥K := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    apply Subtype.ext
    change algebraMap k H x = algebraMap ↥K H (algebraMap ↥K' ↥K (algebraMap k ↥K' x))
    exact (IsScalarTower.algebraMap_apply k ↥K' H x).trans
      (IsScalarTower.algebraMap_apply ↥K' ↥K H _)
  let i := IsScalarTower.toAlgHom ↥K' ↥K H
  let f := Algebra.TensorProduct.map i (AlgHom.id ↥K' H)
  let F := changeTarget.toAlgHom.comp (f.restrictScalars k)
  have formula (a : ↥K) (x : H) : F (a ⊗ₜ[↥K'] x) = p x * (p * q) a.val := by
    change r (β K' hΔ' (x ⊗ₜ[↥K'] a.val)) = _
    rw [β_tmul, map_mul, AlgHom.convMul_apply]
    have right : r (x ⊗ₜ[k] (1 : Q K')) = p x := by
      change e 1 ⊗ₜ[k] x = _
      rw [map_one, hp]
    rw [right]
    apply congrArg (p x * ·)
    generalize Coalgebra.comul (R := k) a.val = z
    induction z using TensorProduct.inductionOn with
    | add b c hb hc => simp only [map_add, hb, hc]
    | tmul b c =>
      rw [Algebra.TensorProduct.lift_tmul]
      change e (TensorTorsor.π K' c) ⊗ₜ[k] b =
        ((1 : Hb) ⊗ₜ[k] b) * (π c ⊗ₜ[k] (1 : H))
      rw [he, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  let L := K.map π
  let G := Algebra.TensorProduct.map L.val (AlgHom.id k H)
  have same : F.range = G.range := by
    have pF (x : H) : p x ∈ F.range := by
      refine ⟨(1 : K) ⊗ₜ[↥K'] x, ?_⟩
      erw [formula, Subalgebra.coe_one]
      exact (congrArg (p x * ·) (map_one (p * q).ofConv)).trans (mul_one _)
    have pG (x : H) : p x ∈ G.range := by rw [hp]; exact ⟨(1 : L) ⊗ₜ[k] x, rfl⟩
    have qG (x : H) (hx : x ∈ K) : q x ∈ G.range := by
      rw [hq]
      exact ⟨(⟨π x, x, hx, rfl⟩ : L) ⊗ₜ[k] (1 : H), rfl⟩
    have qF : ∀ x ∈ K, q x ∈ F.range := by
      apply (translated_mem K hΔ F.range p q pF).mp
      intro x hx
      refine ⟨(⟨x, hx⟩ : K) ⊗ₜ[↥K'] (1 : H), ?_⟩
      erw [formula, hp]
      exact one_mul _
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      change F z ∈ G.range
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        rw [formula]
        exact mul_mem (pG b) ((translated_mem K hΔ G.range p q pG).mpr qG a a.property)
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
    · rintro _ ⟨z, rfl⟩
      change G z ∈ F.range
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        obtain ⟨x, hx, ex⟩ := Subalgebra.mem_map.mp a.property
        have h := mul_mem (qF x hx) (pF b)
        rw [hq, hp, ex, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h
        exact h
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
  have injF : Function.Injective F := by
    have inj : Function.Injective (i.toLinearMap.rTensor H) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ (fun _ _ h => Subtype.ext h)
    exact fun _ _ h => inj (changeTarget.injective h)
  have injG : Function.Injective G := by
    have inj : Function.Injective (L.val.toLinearMap.rTensor H) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
    exact fun _ _ h => inj h
  have ff : F.toRingHom.FaithfullyFlat := by
    rw [ff_image F injF, same, ← ff_image G injG]
    exact (tensor_extension_iff k ↥L Hb H).mpr inferInstance
  have cancel : changeTarget.symm.toRingEquiv.toRingHom.comp F.toRingHom = f.toRingHom :=
    RingHom.ext fun _ => changeTarget.symm_apply_apply _
  change f.toRingHom.FaithfullyFlat
  rw [← cancel]
  exact RingHom.FaithfullyFlat.respectsIso.1 _ _ ff

end SchemeTheory.HopfSubalgebras
end

section

namespace AbelianVarieties.NOSProofs.HopfFaithfulFlatness.SpectrumSurjectivity

open scoped TensorProduct
open HopfAlgebra WithConv

universe u v w

variable {k : Type u} [Field k]

theorem algHom_eq_of_ker_eq {A : Type*} [CommRing A] [Algebra k A] (z z' : A →ₐ[k] k)
    (h : RingHom.ker z.toRingHom = RingHom.ker z'.toRingHom) : z = z' := by
  have same (a b : A) (e : z a = z b) : z' a = z' b := by
    have mem : a - b ∈ RingHom.ker z.toRingHom := (map_sub z a b).trans (sub_eq_zero.mpr e)
    rw [h] at mem
    exact sub_eq_zero.mp ((map_sub z' a b).symm.trans mem)
  apply AlgHom.ext
  intro a
  exact (z'.commutes (z a)).symm.trans (same _ a (z.commutes (z a)))

private theorem at_maximal [IsAlgClosed k] {A : Type*} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (M : Ideal A) [M.IsMaximal] :
    ∃ f : A →ₐ[k] k, ∀ a ∈ M, f a = 0 := by
  let : Field (A ⧸ M) := Ideal.Quotient.field M
  have : Module.Finite k (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing k _
  let f : (A ⧸ M) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨f.comp (Ideal.Quotient.mkₐ k M), fun a ha => ?_⟩
  exact (congrArg f (Ideal.Quotient.eq_zero_iff_mem.mpr ha)).trans (map_zero f)

theorem exists_algHom_of_finiteType [IsAlgClosed k] {A : Type*} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Nontrivial A] : Nonempty (A →ₐ[k] k) := by
  obtain ⟨M, hm⟩ := Ideal.exists_maximal A
  exact ⟨(at_maximal (k := k) M).choose⟩

/-- A flat nonempty family meets every dominant affine family after forming their
fibre product. A closed point of that product gives compatible evaluations. -/
private theorem meet [IsAlgClosed k] {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra k K] [Algebra k A] [Algebra k B] [Algebra K A] [IsScalarTower k K A]
    [Module.Flat K A] [Nontrivial A] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (j : K →ₐ[k] B) (hj : Function.Injective j) :
    ∃ (a : A →ₐ[k] k) (b : B →ₐ[k] k), a.comp (IsScalarTower.toAlgHom k K A) = b.comp j := by
  let : Algebra K B := j.toRingHom.toAlgebra
  have : IsScalarTower k K B := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  have : Algebra.FiniteType K B := Algebra.FiniteType.of_restrictScalars_finiteType k K B
  let D := A ⊗[K] B
  have inj : Function.Injective (algebraMap A D) :=
    Algebra.TensorProduct.includeLeft_injective (S := K) (A := A)
      (show Function.Injective (algebraMap K B) from hj)
  have : Nontrivial D := inj.nontrivial
  have : Algebra.FiniteType A D := Algebra.FiniteType.baseChange (R := K) (A := B) A
  have : Algebra.FiniteType k D :=
    Algebra.FiniteType.trans (R := k) (S := A) (A := D) inferInstance inferInstance
  obtain ⟨p⟩ := exists_algHom_of_finiteType (k := k) (A := D)
  let l : A →ₐ[K] D := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[K] D := Algebra.TensorProduct.includeRight
  exact ⟨p.comp (l.restrictScalars k), p.comp (r.restrictScalars k),
    AlgHom.ext fun x => congrArg p ((l.commutes x).trans (r.commutes x).symm)⟩

theorem _root_.HopfAlgebra.faithfullyFlat_of_flat_of_injective_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k]
    (K : Type v) [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType k K]
    (H : Type w) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [Algebra K H] [IsScalarTower k K H] (hinj : Function.Injective (algebraMap K H))
    (hcomul : ∀ x : K, Coalgebra.comul (R := k) (algebraMap K H x) =
      TensorProduct.map (IsScalarTower.toAlgHom k K H).toLinearMap (IsScalarTower.toAlgHom k K
        H).toLinearMap
        (Coalgebra.comul (R := k) x))
    (hcounit : ∀ x : K, Coalgebra.counit (R := k) (algebraMap K H x) = Coalgebra.counit (R := k) x)
    [Module.Flat K H] :
    Module.FaithfullyFlat K H := by
  have : Nontrivial H := Bialgebra.nontrivial k
  let i := IsScalarTower.toAlgHom k K H
  let f : K →ₐc[k] H :=
    { i with
      map_smul' := fun r x => map_smul i.toLinearMap r x
      counit_comp := LinearMap.ext hcounit
      map_comp_comul := LinearMap.ext fun x => (hcomul x).symm }
  let restrict (x : WithConv (H →ₐ[k] k)) := toConv (x.ofConv.comp i)
  have mul (x y : WithConv (H →ₐ[k] k)) : restrict (x * y) = restrict x * restrict y :=
    WithConv.ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib x y f)
  refine ⟨fun M hm => ?_⟩
  obtain ⟨z, kills⟩ := at_maximal (k := k) M
  let g := toConv z
  let j := i.comp (Translation.equivalence g).toAlgHom
  obtain ⟨a, b, eq⟩ := meet (A := H) j (hinj.comp (Translation.equivalence g).injective)
  have point : restrict (toConv a) = g * restrict (toConv b) :=
    WithConv.ofConv_injective (eq.trans (Translation.specialize g (b.comp i)))
  let p := toConv a * (toConv b)⁻¹
  have lift : restrict p = g := by
    suffices restrict p * restrict (toConv b) = g * restrict (toConv b) from mul_right_cancel this
    rw [← mul, ← point]
    unfold p
    rw [inv_mul_cancel_right]
  have bound : M.map (algebraMap K H) ≤ RingHom.ker p.ofConv.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact (DFunLike.congr_fun (congrArg WithConv.ofConv lift) x).trans (kills x hx)
  rw [Ideal.smul_top_eq_map]
  apply (Submodule.restrictScalars_eq_top_iff _ _ _).ne.mpr
  exact ne_top_of_le_ne_top (RingHom.ker_ne_top _) bound

end AbelianVarieties.NOSProofs.HopfFaithfulFlatness.SpectrumSurjectivity

end

section

namespace AbelianVarieties.NOSProofs.NilpotentHopfFreeness

open AbelianVarieties.NOSProofs.SubalgebraTensorQuotients.TensorTorsor
open scoped TensorProduct

universe u v

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- Reduction on both factors is balanced because each element of K reduces to a scalar. -/
private theorem reduction (K : Subalgebra k H) :
    ∃ g : H ⊗[↥K] H →+* Q K ⊗[k] Q K, ∀ x y : H,
      g (x ⊗ₜ[↥K] y) = π K x ⊗ₜ[k] π K y := by
  let D := Q K ⊗[k] Q K
  let l : Q K →ₐ[k] D := Algebra.TensorProduct.includeLeft
  let r : Q K →ₐ[k] D := Algebra.TensorProduct.includeRight
  let : Algebra ↥K D := ((l.comp (π K)).toRingHom.comp (algebraMap ↥K H)).toAlgebra
  have tower := IsScalarTower.of_algebraMap_eq (R := ↥K) (S := ↥K) (A := D) fun _ => rfl
  let L : H →ₐ[↥K] D := { (l.comp (π K)).toRingHom with commutes' := fun _ => rfl }
  let R : H →ₐ[↥K] D :=
    { (r.comp (π K)).toRingHom with
      commutes' := fun a => by
        change r (π K a.val) = l (π K a.val)
        rw [π_eq_algebraMap_counit_of_mem K a.property, r.commutes, l.commutes] }
  refine ⟨(Algebra.TensorProduct.lift L R (fun _ _ => Commute.all _ _)).toRingHom, ?_⟩
  intro x y
  change Algebra.TensorProduct.lift L R (fun _ _ => Commute.all _ _) (x ⊗ₜ[↥K] y) = _
  rw [Algebra.TensorProduct.lift_tmul]
  change (π K x ⊗ₜ[k] (1 : Q K)) * ((1 : Q K) ⊗ₜ[k] π K y) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The discrepancy between a tensor and its projection along a section belongs to
the extended ideal. This works without a basis or any finiteness hypothesis. -/
private theorem discrepancy (K : Subalgebra k H) (s : Q K →ₗ[k] H) (hs : ∀ a, π K (s a) = a)
    (z : H ⊗[k] Q K) :
    z - s.rTensor (Q K) ((π K).toLinearMap.rTensor (Q K) z) ∈
      J K • (⊤ : Submodule H (H ⊗[k] Q K)) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  | tmul x y =>
    have mem : x - s (π K x) ∈ J K := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change π K (x - s (π K x)) = 0
      rw [map_sub, hs, sub_self]
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, ← TensorProduct.sub_tmul]
    have h := Submodule.smul_mem_smul mem
      (Submodule.mem_top : ((1 : H) ⊗ₜ[k] y) ∈ (⊤ : Submodule H (H ⊗[k] Q K)))
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
    exact h

theorem _root_.HopfAlgebra.free_subalgebra_of_isNilpotent_ker_counit
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (_hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K)
    (hnil : IsNilpotent (RingHom.ker ((Bialgebra.counitAlgHom k H).comp K.val).toRingHom)) :
    Module.Free ↥K H := by
  classical
  let I : Ideal ↥K := RingHom.ker ((Bialgebra.counitAlgHom k H).comp K.val).toRingHom
  have image : J K = I.map (algebraMap ↥K H) := by
    apply le_antisymm
    · unfold J
      apply Ideal.span_le.mpr
      rintro x ⟨hx, hz⟩
      exact Ideal.mem_map_of_mem _ (show (⟨x, hx⟩ : K) ∈ I from hz)
    · apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      change (x : H) ∈ J K
      exact Ideal.subset_span ⟨x.property, hx⟩
  have nil : IsNilpotent (J K) := by
    obtain ⟨n, hn⟩ := (show IsNilpotent I from hnil)
    refine ⟨n, ?_⟩
    rw [image, ← Ideal.map_pow, hn, Submodule.zero_eq_bot, Ideal.map_bot]
    rfl
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (π K).toLinearMap LinearMap.id
    (Ideal.Quotient.mkₐ_surjective k (J K))
  have split (x : Q K) : π K (s x) = x := LinearMap.congr_fun hs x
  let f : ↥K ⊗[k] Q K →ₗ[↥K] H := s.liftBaseChange ↥K
  have surj : Function.Surjective f := by
    apply LinearMap.surjective_of_surjective_comp_mkQ_of_isNilpotent I f hnil
    intro a
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
    refine ⟨(1 : K) ⊗ₜ[k] π K x, ?_⟩
    simp only [LinearMap.comp_apply, f, LinearMap.liftBaseChange_tmul, one_smul]
    apply (Submodule.Quotient.eq _).mpr
    rw [Ideal.smul_top_eq_map, ← image]
    change s (π K x) - x ∈ J K
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π K (s (π K x) - x) = 0
    rw [map_sub, split, sub_self]
  let t := ((Algebra.TensorProduct.includeRight : H →ₐ[↥K] H ⊗[↥K] H).restrictScalars k).toLinearMap
  let F : H ⊗[k] Q K →ₗ[H] H ⊗[↥K] H := (t ∘ₗ s).liftBaseChange H
  have pureF (x : H) (y : Q K) : F (x ⊗ₜ[k] y) = x ⊗ₜ[↥K] s y := by
    unfold F
    rw [LinearMap.liftBaseChange_tmul]
    change x • ((1 : H) ⊗ₜ[↥K] s y) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  let j := K.val.toLinearMap.rTensor (Q K)
  have compat (z : ↥K ⊗[k] Q K) : F (j z) = (1 : H) ⊗ₜ[↥K] f z := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, TensorProduct.tmul_add]
    | tmul x y =>
      unfold j f
      rw [LinearMap.rTensor_tmul, pureF, LinearMap.liftBaseChange_tmul,
        ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
  have onto : Function.Surjective F := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb =>
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := hb
      exact ⟨u + v, map_add F _ _⟩
    | tmul x y =>
      obtain ⟨u, rfl⟩ := surj y
      refine ⟨x • j u, ?_⟩
      rw [map_smul, compat, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have bound : LinearMap.ker F ≤ J K • (⊤ : Submodule H (H ⊗[k] Q K)) := by
    obtain ⟨g, hg⟩ := reduction K
    have reduce (z : H ⊗[k] Q K) : g (F z) = (π K).toLinearMap.rTensor (Q K) z := by
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | tmul x y => rw [pureF, hg, split, LinearMap.rTensor_tmul]; rfl
    intro z hz
    have h := discrepancy K s split z
    rw [← reduce, LinearMap.mem_ker.mp hz, map_zero, map_zero, sub_zero] at h
    exact h
  let b := Module.Free.chooseBasis k (Q K)
  have : Module.Free H (H ⊗[k] Q K) := Module.Free.of_basis (Algebra.TensorProduct.basis H b)
  have : Module.Free H (H ⊗[↥K] H) :=
    Module.Free.of_equiv (βEquiv K hΔ).toLinearEquiv.symm
  have : Module.Flat H (H ⊗[↥K] H) := Module.Flat.of_free
  have bij := LinearMap.bijective_of_isNilpotent_of_ker_le_smul_top nil F
    ((Submodule.mkQ_surjective _).comp onto) bound
  have inj : Function.Injective j :=
    Module.Flat.rTensor_preserves_injective_linearMap K.val.toLinearMap Subtype.val_injective
  have faithful : Function.Injective f := by
    intro a b e
    apply inj
    apply bij.1
    rw [compat, compat, e]
  have : Module.Free ↥K (↥K ⊗[k] Q K) := Module.Free.of_basis (Algebra.TensorProduct.basis ↥K b)
  exact Module.Free.of_equiv (LinearEquiv.ofBijective f ⟨faithful, surj⟩)

end AbelianVarieties.NOSProofs.NilpotentHopfFreeness
end
