/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ComapAlgebraMapEqConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.BaseChange.LSpaceMapDomainSubsetSpanImageLSpace
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantDescent

/-! # Injectivity of conorm on degree-zero divisor classes -/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace JacobianVarieties.Pic0.Proofs.ConormInjectivity.AlgebraicCurve.ConDesc

variable {K F K' F' : Type*}
  [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
  [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']

theorem ord_eq_zero_of_forall_comap_ne
    (_hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (v' : Place K' F')
    (hv' : ∀ v : Place K F, v'.toValuationSubring.comap (algebraMap F F') ≠ v.toValuationSubring)
    {f : F} (_hf : f ≠ 0) : v'.ord (algebraMap F F' f) = 0 := by
  have full := ConstantDescent.IsGeneric.full_comap (K := K) (F := F) (w := v') hv'
  have all (x : F) : algebraMap F F' x ∈ v'.toValuationSubring := by
    change x ∈ v'.toValuationSubring.comap (algebraMap F F')
    rw [full]
    exact Subring.mem_top x
  apply v'.ord_eq_zero_of_mem_of_inv_mem (all f)
  rw [← map_inv₀]
  exact all _

private theorem section_principal [IsCurveOver K F] [IsAlgClosed K]
    (D : Divisor.degZero (K := K) (F := F)) (nontrivial : LSpace D.val ≠ ⊥) :
    D.val.IsPrincipal := by
  obtain ⟨f, sectionD, nz⟩ := (Submodule.ne_bot_iff _).mp nontrivial
  let E := D.val + Divisor.divOf (K := K) f
  have effective (v : Place K F) : 0 ≤ E v := by
    unfold E
    rw [add_apply, Divisor.divOf_coeff]
    have bound := (mem_lSpace_iff_ord.mp sectionD).resolve_left nz v
    omega
  have total : Divisor.degree E = 0 := by
    unfold E
    rw [map_add, Divisor.degree_divOf, add_zero]
    exact D.property
  rw [Divisor.degree_sum] at total
  simp only [IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one] at total
  refine ⟨f⁻¹, inv_ne_zero nz, fun v => ?_⟩
  have vanishes : E v = 0 := by
    by_contra ne
    exact ne ((Finset.sum_eq_zero_iff_of_nonneg (fun w _ => effective w)).mp total v
      (Finsupp.mem_support_iff.mpr ne))
  unfold E at vanishes
  rw [add_apply, Divisor.divOf_coeff] at vanishes
  rw [Place.ord_inv]
  exact eq_neg_of_add_eq_zero_left vanishes

variable [IsAlgClosed K] [IsCurveOver K F]
  (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
  (hfg' : ∃ x : F', Transcendental K' x ∧
    FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
  (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)

include hfg hfg' hgen in
theorem above (v : Place K F) :
    ∃ w : Place K' F', ConstantDescent.LiesOver w v ∧
      (∀ f : F, w.ord (algebraMap F F' f) = v.ord f) ∧
      ∀ z : Place K' F', ConstantDescent.LiesOver z v → z = w :=
  Place.exists_comap_algebraMap_eq_of_constantFieldExtension_of_isAlgClosed
    K F K' F' hfg hfg' hgen v

/-- The unique place above a base place. -/
def lift (P : Place K F) : Place K' F' := (above hfg hfg' hgen P).choose

theorem comap_lift (P : Place K F) :
    (lift hfg hfg' hgen P).toValuationSubring.comap (algebraMap F F') = P.toValuationSubring :=
  ((above hfg hfg' hgen P).choose_spec).1

theorem ord_lift (P : Place K F) (f : F) :
    (lift hfg hfg' hgen P).ord (algebraMap F F' f) = P.ord f :=
  ((above hfg hfg' hgen P).choose_spec).2.1 f

theorem eq_lift_of_comap_eq {P : Place K F} {Q' : Place K' F'}
    (h : Q'.toValuationSubring.comap (algebraMap F F') = P.toValuationSubring) :
    Q' = lift hfg hfg' hgen P :=
  ((above hfg hfg' hgen P).choose_spec).2.2 Q' h

theorem lift_injective : Function.Injective (lift (K' := K') (F' := F') hfg hfg' hgen) := by
  intro v u h
  exact Place.ext ((comap_lift hfg hfg' hgen v).symm.trans
    (h.symm ▸ comap_lift hfg hfg' hgen u))

theorem lift_new (v' : Place K' F') (hv' : ∀ v, lift hfg hfg' hgen v ≠ v') (v : Place K F) :
    v'.toValuationSubring.comap (algebraMap F F') ≠ v.toValuationSubring :=
  fun h => hv' v (eq_lift_of_comap_eq hfg hfg' hgen h).symm

/-- The additive extension map on divisors. -/
def conHom : Divisor K F →+ Divisor K' F' :=
  Finsupp.mapDomain.addMonoidHom (lift hfg hfg' hgen)

/-- The extension of a base divisor. -/
def con (D : Divisor K F) : Divisor K' F' := conHom hfg hfg' hgen D

theorem con_apply_lift (D : Divisor K F) (v : Place K F) :
    con hfg hfg' hgen D (lift hfg hfg' hgen v) = D v :=
  Finsupp.mapDomain_apply_of_injective (lift_injective hfg hfg' hgen) D v

theorem con_apply_of_forall_ne (D : Divisor K F) (v' : Place K' F')
    (hv' : ∀ v, lift hfg hfg' hgen v ≠ v') : con hfg hfg' hgen D v' = 0 :=
  Finsupp.mapDomain_of_notMem_range D v' (by rintro ⟨v, hv⟩; exact hv' v hv)

theorem byFiber (D : Divisor K F) (a : Place K' F' → ℤ)
    (hOver : ∀ w v, ConstantDescent.LiesOver w v → a w = D v)
    (away : ∀ w, ConstantDescent.IsGeneric K F w → a w = 0) (w : Place K' F') :
    con hfg hfg' hgen D w = a w := by
  by_cases mem : w ∈ Set.range (lift hfg hfg' hgen)
  · obtain ⟨v, rfl⟩ := mem
    exact (con_apply_lift hfg hfg' hgen D v).trans
      (hOver _ v (comap_lift hfg hfg' hgen v)).symm
  · have off : ∀ v, lift hfg hfg' hgen v ≠ w := fun v eq => mem ⟨v, eq⟩
    exact (con_apply_of_forall_ne hfg hfg' hgen D w off).trans
      (away w (lift_new hfg hfg' hgen w off)).symm

variable [IsAlgClosed K'] [IsCurveOver K' F']

/-- Extension restricted to degree-zero divisors. -/
def conDegZero : Divisor.degZero (K := K) (F := F) →+ Divisor.degZero (K := K') (F := F') :=
  ((conHom hfg hfg' hgen).comp (Divisor.degZero (K := K)
    (F := F)).subtype).codRestrict _ fun D => by
    change Divisor.degree (Finsupp.mapDomain (lift hfg hfg' hgen) D.val) = 0
    have zero := Divisor.mem_degZero.mp D.property
    rw [Divisor.degree_sum] at zero ⊢
    simp only [IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one] at zero ⊢
    change (Finsupp.mapDomain (lift hfg hfg' hgen) D.val).sum (fun _ n => n) = 0
    rw [Finsupp.sum_mapDomain_index_inj (lift_injective hfg hfg' hgen)]
    exact zero

private theorem reflects (D : Divisor.degZero (K := K) (F := F))
    (principal : (con hfg hfg' hgen D.val).IsPrincipal) : D.val.IsPrincipal := by
  obtain ⟨g, nz, coeff⟩ := principal
  apply section_principal D
  intro trivial
  have sec : g⁻¹ ∈ LSpace (con hfg hfg' hgen D.val) := by
    refine mem_lSpace_iff_ord.mpr (Or.inr fun w => ?_)
    rw [coeff, Place.ord_inv]
  have span := lSpace_mapDomain_subset_span_image_lSpace_of_constantFieldExtension_of_isAlgClosed
    K F K' F' hfg hfg' hgen _ (ord_lift hfg hfg' hgen) (lift_injective hfg hfg' hgen)
      (lift_new hfg hfg' hgen) D.val sec
  apply inv_ne_zero nz
  apply (Submodule.mem_bot (R := K')).mp
  refine (Submodule.span_le.mpr ?_ : Submodule.span K'
    ((algebraMap F F') '' (LSpace D.val : Set F)) ≤ ⊥) span
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ LSpace D.val at hx
  rw [trivial, Submodule.mem_bot] at hx
  rw [hx, map_zero]
  exact zero_mem _

/-- The induced homomorphism of degree-zero Picard groups. -/
def conPic0 : Pic0 K F →+ Pic0 K' F' := by
  let u := conDegZero hfg hfg' hgen
  have maps : degreeRelations K F ≤ (degreeRelations K' F').comap u := by
    intro D h
    change D.val.IsPrincipal at h
    obtain ⟨f, nz, coeff⟩ := h
    change (con hfg hfg' hgen D.val).IsPrincipal
    refine ⟨algebraMap F F' f, (map_ne_zero _).mpr nz,
      byFiber hfg hfg' hgen D.val (fun w => w.ord (algebraMap F F' f)) ?_ ?_⟩
    · intro w v lies
      rw [eq_lift_of_comap_eq hfg hfg' hgen lies, ord_lift, coeff]
    · exact fun w generic => ord_eq_zero_of_forall_comap_ne hfg w generic nz
  exact QuotientAddGroup.map _ _ u maps

theorem conPic0_mk (D : Divisor.degZero (K := K) (F := F)) :
    conPic0 hfg hfg' hgen (Pic0.mk D) = Pic0.mk (conDegZero hfg hfg' hgen D) := rfl

theorem _root_.AlgebraicCurve.Pic0.exists_injective_conorm_of_constantFieldExtension_of_isAlgClosed
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [IsAlgClosed K']
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    [IsCurveOver K F] [IsCurveOver K' F']
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤) :
    ∃ ι : Pic0 K F →+ Pic0 K' F', Function.Injective ι ∧
      ∀ (D : Divisor.degZero (K := K) (F := F)) (D' : Divisor.degZero (K := K') (F := F')),
        (∀ (v' : Place K' F') (v : Place K F),
          v'.toValuationSubring.comap (algebraMap F F') = v.toValuationSubring →
            (D' : Divisor K' F') v' = (D : Divisor K F) v) →
        (∀ v' : Place K' F',
          (∀ v : Place K F, v'.toValuationSubring.comap (algebraMap F F') ≠ v.toValuationSubring) →
            (D' : Divisor K' F') v' = 0) →
        ι (Pic0.mk D) = Pic0.mk D' := by
  let u := conDegZero hfg hfg' hgen
  refine ⟨conPic0 hfg hfg' hgen, ?_, fun D E hOver away => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x zero
    obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
    change (QuotientAddGroup.mk (u D) : Pic0 K' F') = 0 at zero
    change (QuotientAddGroup.mk D : Pic0 K F) = 0
    rw [QuotientAddGroup.eq_zero_iff] at zero ⊢
    exact reflects hfg hfg' hgen D zero
  · change Pic0.mk (u D) = Pic0.mk E
    exact congrArg Pic0.mk (Subtype.ext (Finsupp.ext
      (byFiber hfg hfg' hgen D.val E.val hOver away)))

end JacobianVarieties.Pic0.Proofs.ConormInjectivity.AlgebraicCurve.ConDesc
end
