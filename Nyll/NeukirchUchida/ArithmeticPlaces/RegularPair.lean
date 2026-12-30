/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Algebra.Group.Quotient
public import Nyll.NeukirchUchida.ArithmeticPlaces.TwistedAction

/-!
# Two independent regular families of quadratic characters

Vanishing of a row, vanishing of its sum, and agreement of the rows up to
right translation all define open normal subgroups.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open scoped Topology

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- The vector supported at the identity of a group. -/
noncomputable def deltaOne {G : Type*} [Group G] (t : G) : ZMod 2 := by
  classical
  exact if t = 1 then 1 else 0

variable (N : OpenNormalSubgroup Γ)

local notation "Q" => Γ ⧸ N.toSubgroup
local notation "π" => QuotientGroup.mk' N.toSubgroup

/-- Two regular rows of quadratic characters on an open normal subgroup.
Values outside the subgroup play no role. -/
structure RegularPair where
  /-- The first row. -/
  a : Γ → Q → ZMod 2
  /-- The second row. -/
  b : Γ → Q → ZMod 2
  /-- The entries are characters on `N`. -/
  add : ∀ x ∈ N, ∀ y ∈ N,
    a (x * y) = a x + a y ∧ b (x * y) = b x + b y
  /-- Conjugation acts by left translation on the indices. -/
  translate : ∀ x ∈ N, ∀ g : Γ,
    a (g * x * g⁻¹) = (fun t ↦ a x ((π g)⁻¹ * t)) ∧
    b (g * x * g⁻¹) = (fun t ↦ b x ((π g)⁻¹ * t))
  /-- Both rows vanish near the identity. -/
  near : {x | x ∈ N ∧ a x = 0 ∧ b x = 0} ∈ 𝓝 (1 : Γ)
  /-- The distinguished coordinate vectors have independent lifts. -/
  lifts : ∃ x ∈ N, ∃ y ∈ N, a x = deltaOne ∧ b x = 0 ∧ a y = 0 ∧ b y = deltaOne

namespace RegularPair

variable {N} [IsTopologicalGroup Γ] (P : RegularPair N)

/-- Pull back a translation-stable additive condition to an open normal subgroup. -/
def test (p : (Q → ZMod 2) → (Q → ZMod 2) → Prop)
    (pz : p 0 0) (pa : ∀ a b c d, p a b → p c d → p (a + c) (b + d))
    (pt : ∀ a b (s : Q), p a b → p (fun t ↦ a (s * t)) (fun t ↦ b (s * t))) :
    OpenNormalSubgroup Γ := by
  have hz : P.a 1 = 0 ∧ P.b 1 = 0 := (mem_of_mem_nhds P.near).2
  let M : Subgroup Γ := {
    carrier := {x | x ∈ N ∧ p (P.a x) (P.b x)}
    one_mem' := ⟨one_mem _, hz.1.symm ▸ hz.2.symm ▸ pz⟩
    mul_mem' := by
      rintro x y ⟨hx, hpx⟩ ⟨hy, hpy⟩
      refine ⟨mul_mem hx hy, ?_⟩
      rw [(P.add x hx y hy).1, (P.add x hx y hy).2]
      exact pa _ _ _ _ hpx hpy
    inv_mem' := by
      rintro x ⟨hx, hp⟩
      obtain ⟨ha, hb⟩ := P.add x hx x⁻¹ (inv_mem hx)
      rw [mul_inv_cancel, hz.1, eq_comm, ← eq_neg_iff_add_eq_zero,
        ZModModule.neg_eq_self] at ha
      rw [mul_inv_cancel, hz.2, eq_comm, ← eq_neg_iff_add_eq_zero,
        ZModModule.neg_eq_self] at hb
      exact ⟨inv_mem hx, ha ▸ hb ▸ hp⟩ }
  refine ⟨⟨M, M.isOpen_of_mem_nhds (Filter.mem_of_superset P.near ?_)⟩, ⟨?_⟩⟩
  · rintro x ⟨hx, ha, hb⟩
    exact ⟨hx, ha.symm ▸ hb.symm ▸ pz⟩
  · rintro x ⟨hx, hp⟩ g
    refine ⟨Subgroup.Normal.conj_mem (H := N.toSubgroup) x hx g, ?_⟩
    rw [(P.translate _ hx g).1, (P.translate _ hx g).2]
    exact pt _ _ _ hp

/-- Killing the first row gives a normal refinement with elementary abelian
kernel on which the old quotient acts faithfully. -/
def refinement : OpenNormalSubgroup Γ :=
  P.test (fun a _ ↦ a = 0) rfl
    (by rintro a b c d rfl rfl; exact zero_add _)
    (by rintro a b s rfl; rfl)

theorem refinement_le : P.refinement ≤ N := fun _ hx ↦ hx.1

theorem sq_mem_refinement {x : Γ} (hx : x ∈ N) : x ^ 2 ∈ P.refinement := by
  rw [sq]
  exact ⟨mul_mem hx hx, (P.add _ hx _ hx).1.trans (ZModModule.add_self _)⟩

/-- Conjugation on the first row distinguishes every element of the old quotient. -/
theorem detects : ∃ x ∈ N, ∀ g h : Γ,
    (QuotientGroup.mk' P.refinement.toSubgroup) (g * x * g⁻¹) =
    (QuotientGroup.mk' P.refinement.toSubgroup) (h * x * h⁻¹) → π g = π h := by
  obtain ⟨x, hx, _, _, hax, -⟩ := P.lifts
  refine ⟨x, hx, fun g h he ↦ ?_⟩
  have hg : g * x * g⁻¹ ∈ N := Subgroup.Normal.conj_mem (H := N.toSubgroup) _ hx g
  have hh : h * x * h⁻¹ ∈ N := Subgroup.Normal.conj_mem (H := N.toSubgroup) _ hx h
  have he' : P.a (g * x * g⁻¹) = P.a (h * x * h⁻¹) := by
    have hz := (QuotientGroup.eq.mp he).2
    have h₁ := (P.add _ (inv_mem hg) _ hg).1
    rw [inv_mul_cancel, (show P.a 1 = 0 from (mem_of_mem_nhds P.near).2.1)] at h₁
    rw [(P.add _ (inv_mem hg) _ hh).1] at hz
    exact add_left_cancel (h₁.symm.trans hz.symm)
  rw [(P.translate _ hx g).1, (P.translate _ hx h).1, hax] at he'
  have ht := congrFun he' (π h)
  simp only [deltaOne, inv_mul_cancel, ite_true] at ht
  split at ht
  · exact inv_mul_eq_one.mp ‹_›
  · exact (zero_ne_one ht).elim

end RegularPair

end Nyll.NeukirchUchida.ArithmeticPlaces
