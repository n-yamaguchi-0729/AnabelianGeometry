/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.MetabelianOuterSchemeIsomorphism
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso

/-! # Repointing an arithmetic quotient over a centerless group -/

public section

open CategoryTheory CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

namespace AnabelianGeometry.ArithmeticIsomorphisms.OuterEquiv

universe u v w z

variable {P Q : Type u} {H : Type*} {Γ : Type*}
  [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
  [Group H] [TopologicalSpace H] [Group Γ] [TopologicalSpace Γ]
  (p : P →ₜ* Γ) (q : Q →ₜ* Γ)

/-- A change of representatives by full conjugation before taking the target quotient
gives geometric conjugation after descent, provided both maps preserve the same marking. -/
theorem mk_eq_of_repointing
    (hq : Function.Surjective q) (hc : Subgroup.center Γ = ⊥)
    {G J : Type*} [Group G] [TopologicalSpace G] [Group J] [TopologicalSpace J]
    (m : G →ₜ* H) (n : J →ₜ* Q) (hm : Function.Surjective m)
    (e : P ≃ₜ* H) (a b : H ≃ₜ* Q) (s t : G → J)
    (hs : ∀ z, a (m z) = n (s z)) (ht : ∀ z, b (m z) = n (t z))
    (ha : ∀ z, q (a (e z)) = p z) (hb : ∀ z, q (b (e z)) = p z)
    (c : J) (h : ∀ z, t z = c * s z * c⁻¹) :
    mk (p := p.toMonoidHom) (q := q.toMonoidHom) ⟨e.trans a, ha⟩ =
      mk ⟨e.trans b, hb⟩ := by
  apply (mk_eq_mk_iff _ _).mpr
  apply geometricInnerRelated_of_conjugate_of_center_eq_bot p q hq hc (n c)
  intro z
  change b (e z) = n c * a (e z) * (n c)⁻¹
  obtain ⟨v, hv⟩ := hm (e z)
  rw [← hv, hs, ht, h, map_mul, map_mul, map_inv]

/-- Two paths between the target fibers induce the same geometric outer class when
both descended comparisons respect the arithmetic projections. -/
theorem mk_eq_at_paths
    (hq : Function.Surjective q) (hc : Subgroup.center Γ = ⊥)
    {C : Type v} [Category.{w} C] {F G : C ⥤ FintypeCat.{z}}
    (m : Aut F →ₜ* H) (n : Aut G →ₜ* Q) (hm : Function.Surjective m)
    (e : P ≃ₜ* H) (s t : F ≅ G) (a b : H ≃ₜ* Q)
    (hs : ∀ z, a (m z) = n (continuousConjAut s z))
    (ht : ∀ z, b (m z) = n (continuousConjAut t z))
    (ha : ∀ z, q (a (e z)) = p z) (hb : ∀ z, q (b (e z)) = p z) :
    mk (p := p.toMonoidHom) (q := q.toMonoidHom) ⟨e.trans a, ha⟩ =
      mk ⟨e.trans b, hb⟩ :=
  mk_eq_of_repointing p q hq hc m n hm e a b (continuousConjAut s) (continuousConjAut t)
    hs ht ha hb (Aut.of (s.symm ≪≫ t)) (continuousConjAut_eq_conj s t)

end AnabelianGeometry.ArithmeticIsomorphisms.OuterEquiv
