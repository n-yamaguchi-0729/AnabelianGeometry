/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.RegularPair

/-!
# Detecting conjugation using normal subgroups

For any group homomorphisms i,j into a common ambient group, compare the
inverse images of its open normal subgroups. A pair of regular rows supplies
enough tests to produce an intertwining vector of odd support.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open RegularPair

variable {Γ H : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group H]
    {N : OpenNormalSubgroup Γ} (P : RegularPair N) (i j : H →* Γ)
    (hi : N.toSubgroup ≤ i.range)
    (h : ∀ M : OpenNormalSubgroup Γ, M ≤ N → ∀ x, i x ∈ M ↔ j x ∈ M)

local notation "Q" => Γ ⧸ N.toSubgroup
local notation "π" => QuotientGroup.mk' N.toSubgroup

include P h in
private theorem preserve (p : (Q → ZMod 2) → (Q → ZMod 2) → Prop)
    (pz : p 0 0) (pa : ∀ a b c d, p a b → p c d → p (a + c) (b + d))
    (pt : ∀ a b (s : Q), p a b → p (fun t ↦ a (s * t)) (fun t ↦ b (s * t))) (x : H) :
    (i x ∈ N ∧ p (P.a (i x)) (P.b (i x))) ↔
    (j x ∈ N ∧ p (P.a (j x)) (P.b (j x))) :=
  h (P.test p pz pa pt) (fun _ hx ↦ hx.1) x

private theorem shift_delta {G : Type*} [Group G] (u v : G) :
    deltaOne (u * v) = deltaOne (v * u) := by
  unfold deltaOne
  split <;> split <;> first | rfl | grind [mul_eq_one_comm]

include P h in
private theorem compare_rows (x y : H) (hx : i x ∈ N) (hy : i y ∈ N)
    (hx₁ : P.a (i x) = deltaOne) (hx₂ : P.b (i x) = 0)
    (hy₁ : P.a (i y) = 0) (hy₂ : P.b (i y) = deltaOne) (g : H) (t : Q) :
    P.a (j x) ((π (j g))⁻¹ * t) = P.b (j y) (t * (π (i g))⁻¹) := by
  obtain ⟨hx', hx₂'⟩ := (preserve P i j h (fun _ b ↦ b = 0) rfl
    (by rintro a b c d rfl rfl; exact zero_add _) (by rintro a b s rfl; rfl) x).mp ⟨hx, hx₂⟩
  obtain ⟨hy', hy₁'⟩ := (preserve P i j h (fun a _ ↦ a = 0) rfl
    (by rintro a b c d rfl rfl; exact zero_add _) (by rintro a b s rfl; rfl) y).mp ⟨hy, hy₁⟩
  have hxi : i g * i x * (i g)⁻¹ ∈ N := Subgroup.Normal.conj_mem (H := N.toSubgroup) _ hx _
  have hxj : j g * j x * (j g)⁻¹ ∈ N := Subgroup.Normal.conj_mem (H := N.toSubgroup) _ hx' _
  have test := preserve P i j h (fun a b ↦ ∀ r, a r = b (r * (π (i g))⁻¹))
    (fun _ ↦ rfl) (fun a b c d ha hc r ↦ congrArg₂ (· + ·) (ha r) (hc r))
    (by intro a b s hab r; simpa only [mul_assoc] using hab (s * r)) (g * x * g⁻¹ * y)
  simp only [map_mul, map_inv, (P.add _ hxi _ hy).1, (P.add _ hxi _ hy).2,
    (P.add _ hxj _ hy').1, (P.add _ hxj _ hy').2, (P.translate _ hx _).1,
    (P.translate _ hx _).2, (P.translate _ hx' _).1, (P.translate _ hx' _).2,
    hx₁, hx₂, hy₁, hy₂, hx₂', hy₁', Pi.add_apply, Pi.zero_apply, add_zero, zero_add] at test
  exact (test.mp ⟨mul_mem hxi hy, fun _ ↦ shift_delta _ _⟩).2 t

include P h hi in
/-- The image of the first distinguished lift gives an intertwining vector with
nonzero augmentation. Neither surjectivity of `j` nor an identification of any
prime above a rational prime is assumed. -/
theorem exists_intertwiner [Fintype Q] :
    ∃ b : Q → ZMod 2, (∑ t, b t) ≠ 0 ∧
      ∀ g t, b (π (j g) * t * (π (i g))⁻¹) = b t := by
  obtain ⟨x, hx, y, hy, hx₁, hx₂, hy₁, hy₂⟩ := P.lifts
  obtain ⟨u, rfl⟩ := hi hx
  obtain ⟨v, rfl⟩ := hi hy
  refine ⟨P.a (j u), ?_, ?_⟩
  · have test := preserve P i j h (fun a _ ↦ ∑ t, a t = 0) (by simp only [Pi.zero_apply,
    Finset.sum_const_zero])
      (by
        intro a b c d ha hc
        simp only [Pi.add_apply, Finset.sum_add_distrib, ha, hc, zero_add])
      (fun a b s ha ↦ (Equiv.sum_comp (Equiv.mulLeft s) a).trans ha) u
    intro hz
    have hsum := (test.mpr ⟨(h N le_rfl u).mp hx, hz⟩).2
    rw [hx₁, Fintype.sum_eq_single (1 : Q) (by intro t ht; simp only [deltaOne, ht,
      ↓reduceIte])] at hsum
    simp only [deltaOne, ↓reduceIte, one_ne_zero] at hsum
  · intro g t
    have hc := compare_rows P i j h u v hx hy hx₁ hx₂ hy₁ hy₂
    have e (s : Q) : P.a (j u) s = P.b (j v) s := by simpa using hc 1 s
    rw [e]
    simpa only [inv_mul_cancel_left] using (hc g (π (j g) * t)).symm

include h hi in
/-- Two successive regular pairs detect conjugation in the original quotient.
The first creates a faithful elementary abelian layer. The second detects the
simultaneous action on that layer by a fixed point argument. -/
theorem conjugate_mod_openNormal [CompactSpace Γ]
    (pairs : ∀ M : OpenNormalSubgroup Γ, M ≤ N → Nonempty (RegularPair M)) :
    ∃ g : Γ, ∀ x, π (j x) = π (g * i x * g⁻¹) := by
  obtain ⟨R⟩ := pairs N le_rfl
  obtain ⟨S⟩ := pairs R.refinement R.refinement_le
  let U := R.refinement
  let ρ := QuotientGroup.mk' U.toSubgroup
  let T := N.toSubgroup.comap i
  let l := (ρ.comp j).comp T.subtype
  let r := (ρ.comp i).comp T.subtype
  have hl (x : T) : l x ^ 2 = 1 := by
    change ρ (j x) ^ 2 = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (R.sq_mem_refinement ((h _ le_rfl x).mp x.property))
  have hr (x : T) : r x ^ 2 = 1 := by
    change ρ (i x) ^ 2 = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (R.sq_mem_refinement x.property)
  let := Fintype.ofFinite (Γ ⧸ U.toSubgroup)
  obtain ⟨b, hb, ha⟩ := exists_intertwiner S i j (fun _ ht ↦ hi (R.refinement_le ht))
    (fun M hM ↦ h M (hM.trans R.refinement_le))
  obtain ⟨q, hq⟩ := conjugate_of_odd_support l r hl hr b hb (fun x ↦ ha x)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup q
  have hg (x : H) (hx : i x ∈ N) : ρ (j x) = ρ (g * i x * g⁻¹) := by
    rw [map_mul, map_mul, map_inv]
    exact hq ⟨x, hx⟩
  obtain ⟨a, ha, hd⟩ := R.detects
  obtain ⟨y, rfl⟩ := hi ha
  refine ⟨g, fun x ↦ ?_⟩
  have he : π (j x * g) = π (g * i x) := by
    apply hd
    have hc := hg (x * y * x⁻¹) (by
      rw [map_mul, map_mul, map_inv]
      exact Subgroup.Normal.conj_mem (H := N.toSubgroup) _ ha _)
    change ρ _ = ρ _
    rw [map_mul j, map_mul j, map_inv j, map_mul i, map_mul i, map_inv i] at hc
    calc
      _ = ρ (j x * j y * (j x)⁻¹) := by
        rw [map_mul ρ (j x * j y), map_mul ρ (j x), hg y ha]
        simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]
      _ = _ := hc.trans (by simp only [mul_inv_rev, mul_assoc])
  rw [map_mul, map_mul] at he
  rw [map_mul, map_mul, map_inv]
  exact eq_mul_inv_iff_mul_eq.mpr he

end Nyll.NeukirchUchida.ArithmeticPlaces
