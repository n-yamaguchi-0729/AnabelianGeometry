/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Powers
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.RingTheory.Artinian.Module

/-!
# A finiteness criterion by horizontal specialization

On a fixed finite-dimensional rational subspace, finitely many residue
maps suffice to detect equality. A height bound in each residue field
therefore gives finiteness, with no need for a uniform bound across places.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter Height IsLocalRing

variable {K ι : Type*} [Field K] [CharZero K]
    {F : Filter ι} {V : ι → ValuationSubring K}
    [∀ i, NumberField (ResidueField (V i))]

/-- At sufficiently many horizontal places a finite-dimensional rational
subspace is contained in the valuation ring in its entirety. -/
theorem eventually_integral_subspace (hint : ∀ x : K, ∀ᶠ i in F, x ∈ V i)
    {S : Submodule ℚ K} (hS : S.FG) : ∀ᶠ i in F, (S : Set K) ⊆ V i := by
  obtain ⟨s, hs, rfl⟩ := Submodule.fg_def.mp hS
  filter_upwards [(eventually_all_finite hs).mpr fun x _ ↦ hint x] with i hi
  have := isTrivialOn_rat (V i)
  intro x hx
  exact Submodule.span_induction (p := fun y _ ↦ y ∈ V i) hi (V i).zero_mem
    (fun _ _ _ _ ↦ (V i).add_mem _ _) (fun c _ _ ↦ (V i).smul_mem_of_isTrivialOn c) hx

private noncomputable def reduction {S : Submodule ℚ K} {W : ValuationSubring K}
    [CharZero (ResidueField W)] (h : (S : Set K) ⊆ W) : S →ₗ[ℚ] ResidueField W :=
  AddMonoidHom.toRatLinearMap
    { toFun := fun x ↦ residue W ⟨x, h x.property⟩
      map_zero' := map_zero (residue W)
      map_add' := fun x y ↦ map_add (residue W) ⟨x, h x.property⟩ ⟨y, h y.property⟩ }

/-- A set in a finitely generated rational subspace is finite if its reductions
have bounded height at sufficiently many number field places. -/
theorem finite_of_bounded_reductions [F.NeBot] (hint : ∀ x : K, ∀ᶠ i in F, x ∈ V i)
    {s : Set K} (hs : (Submodule.span ℚ s).FG)
    (hb : ∀ᶠ i in F, ∃ B : ℝ, ∀ a : V i, (a : K) ∈ s → mulHeight₁ (residue _ a) ≤ B) :
    s.Finite := by
  let S := Submodule.span ℚ s
  have : Module.Finite ℚ S := Module.Finite.iff_fg.mpr hs
  let P (i : ι) := (S : Set K) ⊆ V i ∧
    ∃ B : ℝ, ∀ a : V i, (a : K) ∈ s → mulHeight₁ (residue _ a) ≤ B
  have hp : ∀ᶠ i in F, P i := (eventually_integral_subspace hint hs).and hb
  let f (i : Subtype P) := reduction (W := V i.val) i.property.1
  obtain ⟨t, ht⟩ := Finset.exists_inf_le fun i ↦ LinearMap.ker (f i)
  let B (i : Subtype P) := i.property.2.choose
  let T (i : Subtype P) := {a : ResidueField (V i.val) | mulHeight₁ a ≤ B i}
  have (i : Subtype P) : Finite (T i) := NumberField.finite_setOfPred_mulHeight₁_le _ _
  let g (x : s) : S := ⟨x, Submodule.subset_span x.property⟩
  let r (x : s) (i : t) : T i.val :=
    ⟨f i.val (g x), i.val.property.2.choose_spec ⟨_, i.val.property.1 (g x).property⟩ x.property⟩
  refine Set.finite_coe_iff.mp (Finite.of_injective r ?_)
  intro x y he
  have hxy : g x - g y ∈ t.inf (fun i ↦ LinearMap.ker (f i)) := by
    simp only [Finset.inf_eq_iInf, Submodule.mem_iInf, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact fun i hi ↦ congrArg Subtype.val (congrFun he ⟨i, hi⟩)
  by_contra hne
  have hn : ((g x - g y : S) : K) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h)
  obtain ⟨i, hi, hu⟩ := (hp.and (hint ((g x - g y : S) : K)⁻¹)).exists
  exact residue_ne_zero ⟨_, hi.1 (g x - g y).property⟩ hn hu (ht ⟨i, hi⟩ hxy)

end Nyll.NeukirchUchida.Horizontal
