/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.Algebra.Ring.Action.End
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Algebra, divisors, and base change

Semilinear automorphisms act compatibly on valuation rings, residue fields, and degree-zero
divisor classes.
-/

@[expose] public section

noncomputable section

open IsLocalRing

namespace AlgebraicCurve

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

/-- Pairs of field automorphisms compatible with the base-field algebra map. -/
def SemilinearAut : Subgroup (RingAut F × RingAut K) where
  carrier := {p | ∀ a : K, p.1 (algebraMap K F a) = algebraMap K F (p.2 a)}
  one_mem' _ := rfl
  mul_mem' {p q} hp hq a := (congrArg p.1 (hq a)).trans (hp (q.2 a))
  inv_mem' {p} hp a := by
    have transport := hp (p.2.symm a)
    rw [RingEquiv.apply_symm_apply] at transport
    exact (congrArg p.1.symm transport.symm).trans (p.1.symm_apply_apply _)

namespace SemilinearAut

variable {K F}

theorem mem_iff {p : RingAut F × RingAut K} :
    p ∈ SemilinearAut K F ↔ ∀ a : K, p.1 (algebraMap K F a) = algebraMap K F (p.2 a) :=
  Iff.rfl

/-- The function-field automorphism of a semilinear automorphism. -/
def toRingAut (g : SemilinearAut K F) : F ≃+* F := g.val.1

/-- The base-field automorphism of a semilinear automorphism. -/
def baseAut (g : SemilinearAut K F) : K ≃+* K := g.val.2

theorem commutes (g : SemilinearAut K F) (a : K) :
    toRingAut g (algebraMap K F a) = algebraMap K F (baseAut g a) :=
  g.prop a

@[simp] theorem toRingAut_one : toRingAut (1 : SemilinearAut K F) = 1 := rfl

@[simp] theorem baseAut_one : baseAut (1 : SemilinearAut K F) = 1 := rfl

@[simp] theorem toRingAut_mul (g h : SemilinearAut K F) :
    toRingAut (g * h) = toRingAut g * toRingAut h := rfl

@[simp] theorem baseAut_mul (g h : SemilinearAut K F) :
    baseAut (g * h) = baseAut g * baseAut h := rfl

@[simp] theorem toRingAut_inv (g : SemilinearAut K F) :
    toRingAut g⁻¹ = (toRingAut g).symm := rfl

@[simp] theorem baseAut_inv (g : SemilinearAut K F) :
    baseAut g⁻¹ = (baseAut g).symm := rfl

/-- Forget the scalar automorphism while preserving composition. -/
def fieldAction : SemilinearAut K F →* RingAut F :=
  (MonoidHom.fst (RingAut F) (RingAut K)).comp (SemilinearAut K F).subtype

instance : MulSemiringAction (SemilinearAut K F) F :=
  MulSemiringAction.compHom F (fieldAction (K := K) (F := F))

@[simp]
theorem smul_def (g : SemilinearAut K F) (x : F) : g • x = toRingAut g x := rfl

theorem inv_smul_def (g : SemilinearAut K F) (x : F) : g⁻¹ • x = (toRingAut g).symm x := rfl

theorem smul_algebraMap (g : SemilinearAut K F) (a : K) :
    g • algebraMap K F a = algebraMap K F (baseAut g a) :=
  commutes g a

/-- An algebra automorphism viewed as a semilinear automorphism with identity base action. -/
def ofAlgAut : (F ≃ₐ[K] F) →* SemilinearAut K F where
  toFun σ := ⟨((σ : F ≃+* F), 1), fun a => σ.commutes a⟩
  map_one' := Subtype.ext (Prod.ext (RingEquiv.ext fun _ => rfl) (RingEquiv.ext fun _ => rfl))
  map_mul' _ _ := Subtype.ext (Prod.ext (RingEquiv.ext fun _ => rfl) (RingEquiv.ext fun _ => rfl))
@[simp]
theorem toRingAut_ofAlgAut (σ : F ≃ₐ[K] F) : toRingAut (ofAlgAut σ) = (σ : F ≃+* F) := rfl
@[simp]
theorem baseAut_ofAlgAut (σ : F ≃ₐ[K] F) : baseAut (ofAlgAut σ) = 1 := rfl
@[simp]
theorem ofAlgAut_smul (σ : F ≃ₐ[K] F) (x : F) : ofAlgAut σ • x = σ x := rfl

end SemilinearAut

namespace SemilinearAut

open scoped Pointwise

variable {K F}
variable (g : SemilinearAut K F)

theorem pointwise_smul_top : g • (⊤ : ValuationSubring F) = ⊤ := by
  apply top_unique
  intro x _
  exact ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.mpr (ValuationSubring.mem_top _)

/-- Membership in a translated ring is tested in the original coordinates. -/
theorem mem_translated_ring (A : ValuationSubring F) (x : F) :
    toRingAut g x ∈ (g • A : ValuationSubring F) ↔ x ∈ A := by
  change g • x ∈ (g • A : ValuationSubring F) ↔ _
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]

/-- Restriction of the function-field equivalence to the two valuation rings. -/
def smulValuationSubringEquiv (A : ValuationSubring F) :
    A ≃+* (g • A : ValuationSubring F) :=
  Place.restrictRingIso (toRingAut g) A _ (mem_translated_ring g A)

@[simp]
theorem coe_smulValuationSubringEquiv_apply (A : ValuationSubring F) (x : A) :
    ((smulValuationSubringEquiv g A x : (g • A : ValuationSubring F)) : F) = g • (x : F) :=
  rfl

instance : SMul (SemilinearAut K F) (Place K F) where
  smul σ v :=
    { toValuationSubring := σ • v.toValuationSubring
      algebraMap_mem' := fun a => by
        apply ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.mpr
        rw [smul_algebraMap]
        exact v.algebraMap_mem' _
      ne_top' := fun full => v.ne_top' (by
        apply top_unique
        intro x _
        apply (mem_translated_ring σ v.toValuationSubring x).mp
        rw [full]
        exact ValuationSubring.mem_top _)
      isPrincipalIdealRing' := by
        let e := smulValuationSubringEquiv σ v.toValuationSubring
        exact IsPrincipalIdealRing.of_surjective e e.surjective }

variable (v : Place K F)

@[simp]
theorem smul_toValuationSubring : (g • v).toValuationSubring = g • v.toValuationSubring :=
  rfl

instance : MulAction (SemilinearAut K F) (Place K F) where
  one_smul w := Place.ext (one_smul (SemilinearAut K F) w.toValuationSubring)
  mul_smul σ τ w := Place.ext (mul_smul σ τ w.toValuationSubring)

theorem ord_smul (f : F) : (g • v).ord (g • f) = v.ord f :=
  v.ord_transport (g • v) (toRingAut g)
    (smulValuationSubringEquiv g v.toValuationSubring) (fun _ => rfl) f

/-- The residue-field equivalence induced by the semilinear action on the place. -/
def smulResidueRingEquiv : v.ResidueField ≃+* (g • v).ResidueField :=
  IsLocalRing.ResidueField.mapEquiv (smulValuationSubringEquiv g v.toValuationSubring)

theorem smulResidueRingEquiv_algebraMap (a : K) :
    smulResidueRingEquiv g v (algebraMap K v.ResidueField a)
      = algebraMap K (g • v).ResidueField (baseAut g a) := by
  let e := smulValuationSubringEquiv g v.toValuationSubring
  have constants : e (algebraMap K v.toValuationSubring a) =
      algebraMap K (g • v).toValuationSubring (baseAut g a) :=
    Subtype.ext (commutes g a)
  change IsLocalRing.ResidueField.mapEquiv e
    (residue _ (algebraMap K v.toValuationSubring a)) =
    residue _ (algebraMap K (g • v).toValuationSubring (baseAut g a))
  erw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue, constants]
  rfl

@[simp]
theorem deg_smul : (g • v).deg = v.deg :=
  (Algebra.finrank_eq_of_equiv_equiv (baseAut g) (smulResidueRingEquiv g v)
    (RingHom.ext fun a => (smulResidueRingEquiv_algebraMap g v a).symm)).symm

end SemilinearAut

namespace SemilinearAut

open scoped Pointwise

variable {K F}

instance : DistribMulAction (SemilinearAut K F) (Divisor K F) :=
  Finsupp.comapDistribMulAction

theorem divisor_smul_def (g : SemilinearAut K F) (D : Divisor K F) :
    g • D = Finsupp.mapDomain (g • ·) D := rfl
@[simp]
theorem smul_single (g : SemilinearAut K F) (v : Place K F) (n : ℤ) :
    g • Finsupp.single v n = Finsupp.single (g • v) n := by
  exact Finsupp.mapDomain_single (f := fun w : Place K F => g • w) (a := v) (b := n)

theorem divisor_smul_apply_smul (g : SemilinearAut K F) (D : Divisor K F) (v : Place K F) :
    (g • D) (g • v) = D v :=
  Finsupp.mapDomain_apply_of_injective (MulAction.injective g) D v

theorem divisor_smul_apply (g : SemilinearAut K F) (D : Divisor K F) (w : Place K F) :
    (g • D) w = D (g⁻¹ • w) :=
  (congrArg (fun v => (g • D) v) (smul_inv_smul g w).symm).trans
    (divisor_smul_apply_smul g D _)

@[simp]
theorem degree_smul (g : SemilinearAut K F) (D : Divisor K F) :
    Divisor.degree (g • D) = Divisor.degree D := by
  classical
  rw [Divisor.degree_sum, Divisor.degree_sum]
  have support (w : Place K F) : g • w ∈ (g • D).support ↔ w ∈ D.support := by
    rw [Finsupp.mem_support_iff, divisor_smul_apply_smul, Finsupp.mem_support_iff]
  symm
  refine Finset.sum_bij (fun w _ => g • w) (fun w hw => (support w).mpr hw)
    (fun _ _ _ _ eq => MulAction.injective g eq) ?_ ?_
  · intro w hw
    refine ⟨g⁻¹ • w, (support _).mp ?_, smul_inv_smul g w⟩
    rwa [smul_inv_smul]
  · intro w _
    rw [divisor_smul_apply_smul, deg_smul]

theorem smul_mem_degZero (g : SemilinearAut K F) {D : Divisor K F}
    (hD : D ∈ Divisor.degZero (K := K) (F := F)) :
    g • D ∈ Divisor.degZero (K := K) (F := F) :=
  Divisor.mem_degZero.mpr ((degree_smul g D).trans (Divisor.mem_degZero.mp hD))

theorem smul_mem_principal (g : SemilinearAut K F) {D : Divisor K F}
    (hD : D ∈ Divisor.principal (K := K) (F := F)) :
    g • D ∈ Divisor.principal (K := K) (F := F) := by
  obtain ⟨f, nz, values⟩ := Divisor.mem_principal.mp hD
  refine Divisor.mem_principal.mpr ⟨toRingAut g f, (map_ne_zero (toRingAut g)).mpr nz, ?_⟩
  intro w
  obtain ⟨v, rfl⟩ : ∃ v : Place K F, g • v = w := ⟨g⁻¹ • w, smul_inv_smul g w⟩
  exact (divisor_smul_apply_smul g D v).trans ((values v).trans (ord_smul g v f).symm)

/-- Restrict the action to the kernel of degree. -/
def degZeroSMulHom (g : SemilinearAut K F) :
    Divisor.degZero (K := K) (F := F) →+ Divisor.degZero (K := K) (F := F) where
  toFun D := ⟨g • D.val, smul_mem_degZero g D.property⟩
  map_zero' := Subtype.ext (smul_zero (A := Divisor K F) g)
  map_add' D E := Subtype.ext (smul_add g D.val E.val)

@[simp]
theorem coe_degZeroSMulHom (g : SemilinearAut K F) (D : Divisor.degZero (K := K) (F := F)) :
    (degZeroSMulHom g D : Divisor K F) = g • (D : Divisor K F) := rfl

/-- Send a degree-zero divisor to the class of its translate and descend. -/
def translateClass (g : SemilinearAut K F) : Pic0 K F →+ Pic0 K F :=
  QuotientAddGroup.lift (degreeRelations K F)
    ((QuotientAddGroup.mk' (degreeRelations K F)).comp (degZeroSMulHom g))
    fun D h =>
      (QuotientAddGroup.eq_zero_iff (N := degreeRelations K F) (degZeroSMulHom g D)).mpr
        (smul_mem_principal g (D := D.val) h)

instance : SMul (SemilinearAut K F) (Pic0 K F) := ⟨fun g => translateClass g⟩

theorem pic0_smul_mk (g : SemilinearAut K F) (D : Divisor.degZero (K := K) (F := F)) :
    g • (Pic0.mk D) = Pic0.mk (degZeroSMulHom g D) := rfl

instance : DistribMulAction (SemilinearAut K F) (Pic0 K F) where
  one_smul x := by
    obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
    exact congrArg Pic0.mk (show degZeroSMulHom (1 : SemilinearAut K F) D = D from
      Subtype.ext (one_smul (SemilinearAut K F) D.val))
  mul_smul g h x := by
    obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
    have compose : degZeroSMulHom (g * h) D = degZeroSMulHom g (degZeroSMulHom h D) :=
      Subtype.ext (mul_smul g h D.val)
    exact congrArg Pic0.mk compose
  smul_zero g := map_zero (translateClass g)
  smul_add g := map_add (translateClass g)

end SemilinearAut

end AlgebraicCurve

namespace AlgebraicCurve

namespace SemilinearAut

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem smul_zsmul (g : SemilinearAut K F) (m : ℤ) (x : Pic0 K F) :
    g • (m • x) = m • (g • x) :=
  map_zsmul (translateClass g) m x

theorem smul_mem_torsion (g : SemilinearAut K F) {n : ℕ} {x : Pic0 K F}
    (hx : x ∈ Pic0.torsion K F n) : g • x ∈ Pic0.torsion K F n :=
  Pic0.mem_torsion.mpr ((smul_zsmul g (n : ℤ) x).symm.trans
    ((congrArg (translateClass g) (Pic0.mem_torsion.mp hx)).trans (map_zero (translateClass g))))

/-- Restrict the translated class homomorphism to the multiplication kernel. -/
def translateTorsion (n : ℕ) (g : SemilinearAut K F) :
    Pic0.torsion K F n →+ Pic0.torsion K F n :=
  ((translateClass g).comp (Pic0.torsion K F n).subtype).codRestrict _
    (fun x => smul_mem_torsion g x.property)

instance instSMulTorsion (n : ℕ) : SMul (SemilinearAut K F) (Pic0.torsion K F n) :=
  ⟨fun g => translateTorsion n g⟩

@[simp]
theorem coe_torsion_smul {n : ℕ} (g : SemilinearAut K F) (x : Pic0.torsion K F n) :
    ((g • x : Pic0.torsion K F n) : Pic0 K F) = g • (x : Pic0 K F) := rfl

instance instDistribMulActionTorsion (n : ℕ) : DistribMulAction (SemilinearAut K F)
  (Pic0.torsion K F n) where
  one_smul x := Subtype.ext <| one_smul (SemilinearAut K F) (x : Pic0 K F)
  mul_smul g h x := Subtype.ext <| mul_smul g h (x : Pic0 K F)
  smul_zero g := map_zero (translateTorsion n g)
  smul_add g := map_add (translateTorsion n g)

end SemilinearAut

namespace Pic0

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

instance instModuleZModTorsion (n : ℕ) : Module (ZMod n) (torsion K F n) :=
  AddCommGroup.zmodModule fun x => Subtype.ext (by
    change ((n • x : torsion K F n) : Pic0 K F) = 0
    rw [AddSubgroupClass.coe_nsmul]
    simpa only [natCast_zsmul] using (mem_torsion.mp x.property))

end Pic0

namespace SemilinearAut

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

instance instSMulCommClassZModTorsion (n : ℕ) :
    SMulCommClass (SemilinearAut K F) (ZMod n) (Pic0.torsion K F n) where
  smul_comm g c x :=
    ZMod.map_smul (translateTorsion n g) c x

end SemilinearAut

namespace Place

variable {k F L : Type*} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

/-- Field automorphisms over an intermediate field act through the semilinear place action. -/
@[instance_reducible] def galoisPlaceAction : MulAction (L ≃ₐ[F] L) (Place k L) :=
  MulAction.compHom (Place k L)
    ((SemilinearAut.ofAlgAut (K := k) (F := L)).comp (AlgEquiv.restrictScalarsHom k))

attribute [local instance] galoisPlaceAction

theorem galois_smul_eq (σ : L ≃ₐ[F] L) (w : Place k L) :
    σ • w = SemilinearAut.ofAlgAut (σ.restrictScalars k) • w := rfl

open scoped Pointwise in
theorem mem_galois_smul_iff (σ : L ≃ₐ[F] L) (w : Place k L) (x : L) :
    x ∈ (σ • w).toValuationSubring ↔ σ.symm x ∈ w.toValuationSubring := by
  change x ∈ (SemilinearAut.ofAlgAut (σ.restrictScalars k) • w.toValuationSubring :
    ValuationSubring L) ↔ _
  exact ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem
    (g := SemilinearAut.ofAlgAut (σ.restrictScalars k)) (S := w.toValuationSubring) (x := x)

theorem ord_galois_apply_of_fix {σ : L ≃ₐ[F] L} {w : Place k L} (h : σ • w = w) (x : L) :
    w.ord (σ x) = w.ord x :=
  (congrArg (fun v : Place k L => v.ord (σ x)) h.symm).trans
    (SemilinearAut.ord_smul (SemilinearAut.ofAlgAut (σ.restrictScalars k)) w x)

end Place

end AlgebraicCurve
