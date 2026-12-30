/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech

/-! # Two local divisor bounds and their overlap

We identify matching pairs by the first projection. The difference map
followed by inclusion is a coproduct. Its image therefore consists of
sums of local sections, which the off-chart extension kills modulo
bounded and diagonal families.
-/

@[expose] public noncomputable section

open WithZero

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Functions satisfying the divisor bound on the specified set of places. -/
def lSpaceOn (S : Set (Place K F)) (D : Divisor K F) : Submodule K F where
  carrier := {f | ∀ v ∈ S, v.adicValuation f ≤ exp (D v)}
  zero_mem' := fun v _ => (v.valuationBall (D v)).zero_mem
  smul_mem' := fun r _ h v i => (v.valuationBall (D v)).smul_mem r (h v i)
  add_mem' := fun h k v i => (v.valuationBall (D v)).add_mem (h v i) (k v i)

theorem mem_lSpaceOn_iff {S : Set (Place K F)} {D : Divisor K F} {f : F} :
    f ∈ lSpaceOn S D ↔ ∀ v ∈ S, v.adicValuation f ≤ exp (D v) := Iff.rfl

theorem mem_lSpaceOn_iff_ord {S : Set (Place K F)} {D : Divisor K F} {f : F} :
    f ∈ lSpaceOn S D ↔ ∀ v ∈ S, f = 0 ∨ -D v ≤ v.ord f :=
  forall₂_congr fun v _ => v.adicValuation_le_exp_iff

theorem lSpaceOn_anti {S₀ S₁ : Set (Place K F)} (h : S₀ ⊆ S₁) (D : Divisor K F) :
    lSpaceOn S₁ D ≤ lSpaceOn S₀ D :=
  fun _ a v i => a v (h i)

theorem riemannRochSpace_le_lSpaceOn (S : Set (Place K F)) (D : Divisor K F) :
    riemannRochSpace D ≤ lSpaceOn S D :=
  fun _ a v _ => a v

theorem lSpaceOn_mono {D E : Divisor K F} (hDE : D ≤ E) (S : Set (Place K F)) :
    lSpaceOn S D ≤ lSpaceOn S E :=
  fun _ a v i => (a v i).trans (exp_le_exp.mpr (hDE v))

@[simp] theorem lSpaceOn_univ (D : Divisor K F) :
    lSpaceOn (Set.univ : Set (Place K F)) D = riemannRochSpace D :=
  le_antisymm (fun _ h v => h v trivial) (riemannRochSpace_le_lSpaceOn _ D)

@[simp] theorem lSpaceOn_empty (D : Divisor K F) :
    lSpaceOn (∅ : Set (Place K F)) D = ⊤ :=
  top_unique fun _ _ _ e => False.elim e

theorem lSpaceOn_union (S₀ S₁ : Set (Place K F)) (D : Divisor K F) :
    lSpaceOn (S₀ ∪ S₁) D = lSpaceOn S₀ D ⊓ lSpaceOn S₁ D := by
  refine le_antisymm (le_inf (lSpaceOn_anti Set.subset_union_left D)
    (lSpaceOn_anti Set.subset_union_right D)) ?_
  exact fun _ h v hv => hv.elim (h.1 v) (h.2 v)

theorem lSpaceOn_inf_eq_of_cover {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ)
    (D : Divisor K F) :
    lSpaceOn S₀ D ⊓ lSpaceOn S₁ D = riemannRochSpace D :=
  (lSpaceOn_union _ _ _).symm.trans ((congrArg (fun S => lSpaceOn S D) hcover).trans
    (lSpaceOn_univ D))

theorem lSpaceOn_eq_iInf_singleton (S : Set (Place K F)) (D : Divisor K F) :
    lSpaceOn S D = ⨅ v ∈ S, lSpaceOn {v} D := by
  refine le_antisymm (le_iInf fun v => le_iInf fun i =>
    lSpaceOn_anti (Set.singleton_subset_iff.mpr i) D) ?_
  intro f hf v i
  exact ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hf v) i) v rfl

theorem mem_lSpaceOn_singleton_iff {v : Place K F} {D : Divisor K F} {f : F} :
    f ∈ lSpaceOn {v} D ↔ f = 0 ∨ -D v ≤ v.ord f := by
  simpa only [Set.mem_singleton_iff, forall_eq] using
    (mem_lSpaceOn_iff_ord (S := {v}) (D := D) (f := f))

/-- The two-chart presentation of divisor sections. -/
@[reducible] def cechSections (S₀ S₁ : Set (Place K F)) (D : Divisor K F) :
    TwoChartCech.Sections (TwoChartCech.Cover.trivial K) :=
  TwoChartCech.Sections.ofSubmodules (lSpaceOn S₀ D) (lSpaceOn S₁ D) (lSpaceOn (S₀ ∩ S₁) D)
    (lSpaceOn_anti Set.inter_subset_left D) (lSpaceOn_anti Set.inter_subset_right D)

/-- Difference of restrictions on the overlap. -/
abbrev cechDiff (S₀ S₁ : Set (Place K F)) (D : Divisor K F) :
    (lSpaceOn S₀ D × lSpaceOn S₁ D) →ₗ[K] lSpaceOn (S₀ ∩ S₁) D :=
  (cechSections S₀ S₁ D).cechDiff

/-- Compatible sections on the two charts. -/
abbrev cechH0 (S₀ S₁ : Set (Place K F)) (D : Divisor K F) :
    Submodule K (lSpaceOn S₀ D × lSpaceOn S₁ D) :=
  (cechSections S₀ S₁ D).H0
/-- The quotient by differences of chart sections. -/
abbrev cechH1 (S₀ S₁ : Set (Place K F)) (D : Divisor K F) : Type _ :=
  (cechSections S₀ S₁ D).H1

theorem cechH0_eq (S₀ S₁ : Set (Place K F)) (D : Divisor K F) :
    cechH0 S₀ S₁ D = (cechSections S₀ S₁ D).H0 := rfl

theorem cechH1_eq (S₀ S₁ : Set (Place K F)) (D : Divisor K F) :
    cechH1 S₀ S₁ D = (cechSections S₀ S₁ D).H1 := rfl

theorem coe_cechDiff_apply {S₀ S₁ : Set (Place K F)} {D : Divisor K F}
    (p : lSpaceOn S₀ D × lSpaceOn S₁ D) :
    (cechDiff S₀ S₁ D p : F) = (p.2 : F) - p.1 :=
  congrArg (fun z : lSpaceOn (S₀ ∩ S₁) D => z.val) ((cechSections S₀ S₁ D).cechDiff_apply p)

theorem mem_cechH0_iff {S₀ S₁ : Set (Place K F)} {D : Divisor K F}
    (p : lSpaceOn S₀ D × lSpaceOn S₁ D) :
    p ∈ cechH0 S₀ S₁ D ↔ (p.1 : F) = p.2 :=
  TwoChartCech.Sections.mem_H0_ofSubmodules_iff _ _ _ _ _ p

theorem map_subtype_range_cechDiff (S₀ S₁ : Set (Place K F)) (D : Divisor K F) :
    (LinearMap.range (cechDiff S₀ S₁ D)).map (lSpaceOn (S₀ ∩ S₁) D).subtype
      = lSpaceOn S₀ D ⊔ lSpaceOn S₁ D := by
  rw [← LinearMap.range_comp]
  change LinearMap.range ((-(lSpaceOn S₀ D).subtype).coprod (lSpaceOn S₁ D).subtype) = _
  rw [LinearMap.range_coprod, LinearMap.range_neg, Submodule.range_subtype, Submodule.range_subtype]

theorem mem_range_cechDiff_iff {S₀ S₁ : Set (Place K F)} {D : Divisor K F}
    (g : lSpaceOn (S₀ ∩ S₁) D) :
    g ∈ LinearMap.range (cechDiff S₀ S₁ D) ↔ (g : F) ∈ lSpaceOn S₀ D ⊔ lSpaceOn S₁ D := by
  rw [← map_subtype_range_cechDiff]
  exact ⟨fun h => ⟨g, h, rfl⟩, fun ⟨x, hx, e⟩ => (Subtype.ext e : x = g) ▸ hx⟩

/-- Identification of compatible sections with global sections. -/
def cechH0Equiv {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ) (D : Divisor K F) :
    cechH0 S₀ S₁ D ≃ₗ[K] riemannRochSpace D := by
  let proj : cechH0 S₀ S₁ D →ₗ[K] F := (lSpaceOn S₀ D).subtype ∘ₗ
    (LinearMap.fst K _ _) ∘ₗ (cechH0 S₀ S₁ D).subtype
  have same (x : cechH0 S₀ S₁ D) : proj x = x.val.2.val := (mem_cechH0_iff _).mp x.property
  have inj : Function.Injective proj := fun x y h =>
    Subtype.ext (Prod.ext (Subtype.ext h) (Subtype.ext ((same x).symm.trans (h.trans (same y)))))
  refine (LinearEquiv.ofInjective proj inj).trans (LinearEquiv.ofEq _ _ ?_)
  rw [← lSpaceOn_inf_eq_of_cover hcover]
  ext f
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val.1.property, (same x).symm ▸ x.val.2.property⟩
  · intro h
    exact ⟨⟨(⟨f,h.1⟩, ⟨f,h.2⟩), (mem_cechH0_iff _).mpr rfl⟩, rfl⟩

@[simp] theorem coe_cechH0Equiv_apply {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ)
    (D : Divisor K F) (p : cechH0 S₀ S₁ D) :
    (cechH0Equiv hcover D p : F) = ((p.val.1 : lSpaceOn S₀ D) : F) := rfl

variable (K) in
/-- Indicator of the complement of the chart. -/
def offChartIndicator (S : Set (Place K F)) : repartitions K F :=
  ⟨(Sᶜ).indicator 1, mem_repartitions_of_forall_le_exp 0 _ fun v => by
    change v.adicValuation ((Sᶜ).indicator (1 : Place K F → F) v) ≤ exp (0 : ℤ)
    rw [exp_zero, ← v.mem_iff_adicValuation_le_one]
    by_cases h : v ∈ Sᶜ
    · rw [Set.indicator_of_mem h]
      exact one_mem _
    · rw [Set.indicator_of_notMem h]
      exact zero_mem _⟩

open Classical in
theorem coe_offChartIndicator_apply (S : Set (Place K F)) (v : Place K F) :
    (offChartIndicator K S : Place K F → F) v = if v ∈ S then 0 else 1 := by
  change (Sᶜ).indicator (1 : Place K F → F) v = _
  by_cases h : v ∈ S
  · rw [Set.indicator_of_notMem (show v ∉ Sᶜ from fun a => a h), ite_eq_left h]
  · rw [ite_eq_right h]
    exact Set.indicator_of_mem (show v ∈ Sᶜ from h) _

variable (K) in
/-- Extend a function to a repartition supported off the chart. -/
def extendOffChart (S₀ : Set (Place K F)) : F →ₗ[K] ↥(repartitions K F) :=
  LinearMap.mulLeft K (offChartIndicator K S₀) ∘ₗ
    (Algebra.linearMap F (repartitions K F)).restrictScalars K

open Classical in
theorem coe_extendOffChart_apply (S₀ : Set (Place K F)) (f : F) (v : Place K F) :
    (extendOffChart K S₀ f : Place K F → F) v = if v ∈ S₀ then 0 else f := by
  change (offChartIndicator K S₀).val v * f = _
  rw [coe_offChartIndicator_apply, ite_mul, zero_mul, one_mul]

theorem coe_extendOffChart_apply_of_mem {S₀ : Set (Place K F)} (f : F) {v : Place K F}
    (hv : v ∈ S₀) : (extendOffChart K S₀ f : Place K F → F) v = 0 := by
  classical
  exact (coe_extendOffChart_apply _ _ _).trans (ite_eq_left hv)

theorem coe_extendOffChart_apply_of_not_mem {S₀ : Set (Place K F)} (f : F) {v : Place K F}
    (hv : v ∉ S₀) : (extendOffChart K S₀ f : Place K F → F) v = f := by
  classical
  exact (coe_extendOffChart_apply _ _ _).trans (ite_eq_right hv)

/-- A family which is zero off a chart and agrees there with a local section is bounded. -/
private theorem bounded {S : Set (Place K F)} {D : Divisor K F} {a : repartitions K F}
    {x : F} (hx : x ∈ lSpaceOn S D) (test : ∀ v, a.val v = 0 ∨ a.val v = x ∧ v ∈ S) :
    a ∈ repartitionsOf D := by
  intro v
  change a.val v ∈ v.valuationBall (D v)
  rcases test v with h | ⟨h,i⟩
  · exact h.symm ▸ (v.valuationBall (D v)).zero_mem
  · rw [h]
    exact hx v i

theorem algebraMap_sub_extendOffChart_mem_repartitionsOf {S₀ : Set (Place K F)} {D : Divisor K F}
    {f : F} (hf : f ∈ lSpaceOn S₀ D) :
    algebraMap F (↥(repartitions K F)) f - extendOffChart K S₀ f ∈ repartitionsOf D := by
  apply bounded hf
  intro v
  change f - (extendOffChart K S₀ f).val v = 0 ∨ f - (extendOffChart K S₀ f).val v = f ∧ _
  by_cases i : v ∈ S₀
  · exact Or.inr ⟨by rw [coe_extendOffChart_apply_of_mem _ i, sub_zero], i⟩
  · exact Or.inl (sub_eq_zero.mpr (coe_extendOffChart_apply_of_not_mem _ i).symm)

theorem extendOffChart_mem_repartitionsOf {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ)
    {D : Divisor K F} {f : F} (hf : f ∈ lSpaceOn S₁ D) :
    extendOffChart K S₀ f ∈ repartitionsOf D := by
  apply bounded hf
  intro v
  have h : v ∈ S₀ ∪ S₁ := hcover ▸ Set.mem_univ v
  by_cases i : v ∈ S₀
  · exact Or.inl (coe_extendOffChart_apply_of_mem f i)
  · exact Or.inr ⟨coe_extendOffChart_apply_of_not_mem f i, h.resolve_left i⟩

theorem algebraMap_mem_principalRepartitions (f : F) :
    algebraMap F (↥(repartitions K F)) f ∈ principalRepartitions K F := ⟨f, rfl⟩

/-- The map from overlap sections into first cohomology. -/
def toH1Aux (S₀ S₁ : Set (Place K F)) (D : Divisor K F) : ↥(lSpaceOn (S₀ ∩ S₁) D) →ₗ[K] H1 D :=
  ((repartitionsOf D ⊔ principalRepartitions K F).mkQ ∘ₗ extendOffChart K S₀).domRestrict _

theorem range_cechDiff_le_ker_toH1Aux {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ)
    (D : Divisor K F) :
    LinearMap.range (cechDiff S₀ S₁ D) ≤ LinearMap.ker (toH1Aux S₀ S₁ D) := by
  let N := repartitionsOf D ⊔ principalRepartitions K F
  have kills : lSpaceOn S₀ D ⊔ lSpaceOn S₁ D ≤ N.comap (extendOffChart K S₀) := by
    apply sup_le
    · intro f hf
      have a : algebraMap F (repartitions K F) f ∈ N :=
        Submodule.mem_sup_right (algebraMap_mem_principalRepartitions f)
      have b : algebraMap F (repartitions K F) f - extendOffChart K S₀ f ∈ N :=
        Submodule.mem_sup_left (algebraMap_sub_extendOffChart_mem_repartitionsOf hf)
      have m := N.sub_mem a b
      rw [sub_sub_cancel] at m
      exact m
    · exact fun _ h => Submodule.mem_sup_left (extendOffChart_mem_repartitionsOf hcover h)
  exact fun f hf => (Submodule.Quotient.mk_eq_zero _).mpr
    (kills ((mem_range_cechDiff_iff f).mp hf))

/-- The induced comparison from Čech cohomology to repartition cohomology. -/
def cechH1ToH1 {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ) (D : Divisor K F) :
    cechH1 S₀ S₁ D →ₗ[K] H1 D :=
  Submodule.liftQ _ _ (range_cechDiff_le_ker_toH1Aux hcover D)

@[simp] theorem cechH1ToH1_mk {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ)
    (D : Divisor K F) (f : lSpaceOn (S₀ ∩ S₁) D) :
    cechH1ToH1 hcover D (Submodule.Quotient.mk f)
      = Submodule.Quotient.mk (extendOffChart K S₀ (f : F)) := rfl

end AlgebraicCurve
