/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.Basic
public import Nyll.ProCGroups.Abelian.ArithmeticMetabelianMixedQuotient
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # Mixed quotients of geometric metabelian outer classes -/

@[expose] public section

noncomputable section

open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u v

variable {P Q : Type u} {Γ : Type v}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (σ : Set ℕ) (p : P →ₜ* Γ) (q : Q →ₜ* Γ)

local notation "Marked" => OverQuotientEquiv
  (ContinuousMonoidHom.toMonoidHom (arithmeticMetabelianProjection p))
  (ContinuousMonoidHom.toMonoidHom (arithmeticMetabelianProjection q))

/-- The mixed comparison induced by a metabelian comparison over the arithmetic group. -/
def OverQuotientEquiv.mixedOfMetabelian (e : Marked) :
    OverQuotientEquiv (arithmeticProjection σ p).toMonoidHom
      (arithmeticProjection σ q).toMonoidHom :=
  ⟨mixedEquivOfMetabelian σ p q e.val e.property,
    mixedEquivOfMetabelian_over_base σ p q e.val e.property⟩

/-- The image of a geometric conjugator remains geometric in the mixed quotient. -/
theorem GeometricInnerRelated.mixedOfMetabelian
    {e f : Marked} (h : GeometricInnerRelated e f) :
    GeometricInnerRelated (e.mixedOfMetabelian σ p q) (f.mixedOfMetabelian σ p q) := by
  obtain ⟨c, hc, hconj⟩ := h
  let C := arithmeticMetabelianMixedEquiv σ q
  let m := arithmeticMk σ (arithmeticMetabelianProjection q).ker
  refine ⟨C.symm (m c), ?_, ?_⟩
  · change arithmeticProjection σ q (C.symm (m c)) = 1
    rw [← arithmeticMetabelianMixedEquiv_over_base]
    change arithmeticProjection σ (arithmeticMetabelianProjection q) (C (C.symm (m c))) = 1
    rw [C.apply_symm_apply]
    exact hc
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel σ p.ker) z
  let v := arithmeticMk σ p.ker x
  have eval (a : Marked) :
      C ((a.mixedOfMetabelian σ p q).val v) = m (a.val (arithmeticMetabelianMk p.ker x)) :=
    C.apply_symm_apply (m (a.val (arithmeticMetabelianMk p.ker x)))
  change (f.mixedOfMetabelian σ p q).val v =
    C.symm (m c) * (e.mixedOfMetabelian σ p q).val v * (C.symm (m c))⁻¹
  apply C.injective
  rw [map_mul, map_mul, map_inv, C.apply_symm_apply, eval, eval, hconj, map_mul, map_mul, map_inv]

/-- The original mixed outer class determined by a metabelian outer class. -/
def OuterEquiv.mixedOfMetabelian :
    OuterEquiv (arithmeticMetabelianProjection p).toMonoidHom
      (arithmeticMetabelianProjection q).toMonoidHom →
    OuterEquiv (arithmeticProjection σ p).toMonoidHom
      (arithmeticProjection σ q).toMonoidHom :=
  Quotient.map (OverQuotientEquiv.mixedOfMetabelian σ p q)
    (fun _ _ h => GeometricInnerRelated.mixedOfMetabelian σ p q h)

end AnabelianGeometry.ArithmeticIsomorphisms
