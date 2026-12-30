/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.OuterRepointing
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedCharZero
public import Nyll.NeukirchUchida.Reduction

/-! # Independence of the arithmetic path after recovering the base field -/

public section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.Absolute

universe u v

/-- For a geometrically connected target over a finitely generated field of characteristic
zero, every path realizing the same arithmetic identification gives the same geometric
outer class. The old target quotient need not be marked over the source field. -/
theorem outerEquiv_eq_at_arithmetic_paths
    (k K : Type u) [Field k] [Field K] [CharZero k] [Field.FG k]
    [Algebra k K] [IsSepClosure k K] [IsAlgClosed K]
    {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [GeometricallyConnected g]
    {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Λ]
    (y₀ : Spec (.of Ω) ⟶ Y) (y : Spec (.of Λ) ⟶ Y)
    {P Q : Type v} {H : Type*}
    [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    [Group H] [TopologicalSpace H]
    (p : P →ₜ* Gal(K/k)) (q : Q →ₜ* Gal(K/k))
    (m : π₁ᵉᵗ(y₀) →ₜ* H) (n : π₁ᵉᵗ(y) →ₜ* Q) (hm : Function.Surjective m)
    (hn : ∀ z, q (n z) = arithmeticFundamentalGroupHom k K g y z)
    (e : P ≃ₜ* H) (s t : fiber y₀ ≅ fiber y) (a b : H ≃ₜ* Q)
    (hs : ∀ z, a (m z) = n (continuousConjAut s z))
    (ht : ∀ z, b (m z) = n (continuousConjAut t z))
    (ha : ∀ z, q (a (e z)) = p z) (hb : ∀ z, q (b (e z)) = p z) :
    OuterEquiv.mk (p := p.toMonoidHom) (q := q.toMonoidHom) ⟨e.trans a, ha⟩ =
      OuterEquiv.mk ⟨e.trans b, hb⟩ := by
  have : IsAlgClosure k K := ⟨inferInstance, inferInstance⟩
  have := FieldTheory.essFiniteType_rat_of_fg k ‹Field.FG k›
  have hq : Function.Surjective q := by
    intro γ
    obtain ⟨z, rfl⟩ := arithmeticFundamentalGroupHom_surjective k K g y γ
    exact ⟨n z, hn z⟩
  exact OuterEquiv.mk_eq_at_paths p q hq Nyll.NeukirchUchida.center_eq_bot
    m n hm e s t a b hs ht ha hb

end AnabelianGeometry.Absolute
