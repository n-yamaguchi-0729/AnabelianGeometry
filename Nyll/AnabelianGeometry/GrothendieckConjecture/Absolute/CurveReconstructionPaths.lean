/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.ArithmeticPaths
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepAffineIsom
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint

/-! # A single curve isomorphism for every compatible arithmetic and geometric path -/

public section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.Absolute

universe v

/-- A reconstruction at one marked comparison determines a unique curve isomorphism
simultaneously at every compatible arithmetic path and every geometric path.
The action can be taken on the mixed quotient or on either derived truncation. -/
theorem curveReconstruction_all_paths
    (k K : Type) [Field k] [Field K] [CharZero k] [Field.FG k]
    [Algebra k K] [IsSepClosure k K] [IsAlgClosed K]
    {X Y : Scheme} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) [GeometricallyConnected g]
    [ConnectedSpace (pullback (Spec.algebraMap k K) g : Scheme)]
    {Ω Λ Θ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ] [Field Θ]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) f)
    (y : Spec (.of Λ) ⟶ pullback (Spec.algebraMap k K) g)
    (y₀ : Spec (.of Θ) ⟶ Y)
    {P Q : Type v} {H : Type*}
    [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    [Group H] [TopologicalSpace H]
    (p : P →ₜ* Gal(K/k)) (q : Q →ₜ* Gal(K/k))
    (m : π₁ᵉᵗ(y₀) →ₜ* H)
    (n : π₁ᵉᵗ(y ≫ pullback.snd (Spec.algebraMap k K) g) →ₜ* Q)
    (hm : Function.Surjective m)
    (hn : ∀ z, q (n z) = arithmeticFundamentalGroupHom k K g
      (y ≫ pullback.snd (Spec.algebraMap k K) g) z)
    (e : P ≃ₜ* H)
    (action : OuterEquiv p.toMonoidHom q.toMonoidHom →
      TopologicalAbelianization (Aut (fiber x)) ≃ₜ* TopologicalAbelianization (Aut (fiber y)))
    (s : fiber y₀ ≅ fiber (y ≫ pullback.snd (Spec.algebraMap k K) g)) (a : H ≃ₜ* Q)
    (hs : ∀ z, a (m z) = n (continuousConjAut s z)) (ha : ∀ z, q (a (e z)) = p z)
    (h : ∃! I : X ≅ Y, ∃ hI : I.hom ≫ g = f,
      let Ibar := coefficientBaseChangeSchemeIso (Spec.algebraMap k K) f g I hI
      ∃ u : fiber (x ≫ Ibar.hom) ≅ fiber y, ∀ z,
        geometricAbelianMap x y Ibar.hom u z = action (OuterEquiv.mk ⟨e.trans a, ha⟩) z) :
    ∃! I : X ≅ Y, ∃ hI : I.hom ≫ g = f,
      let Ibar := coefficientBaseChangeSchemeIso (Spec.algebraMap k K) f g I hI
      ∀ (t : fiber y₀ ≅ fiber (y ≫ pullback.snd (Spec.algebraMap k K) g)) (b : H ≃ₜ* Q),
        (∀ z, b (m z) = n (continuousConjAut t z)) → ∀ hb : ∀ z, q (b (e z)) = p z,
        ∀ (v : fiber (x ≫ Ibar.hom) ≅ fiber y) (z : TopologicalAbelianization (Aut (fiber x))),
          geometricAbelianMap x y Ibar.hom v z = action (OuterEquiv.mk ⟨e.trans b, hb⟩) z := by
  obtain ⟨I, ⟨hI, u, hu⟩, uniq⟩ := h
  refine ⟨I, ⟨hI, ?_⟩, ?_⟩
  · intro Ibar t b ht hb v z
    have he := outerEquiv_eq_at_arithmetic_paths k K g y₀ _ p q m n hm hn e s t a b hs ht ha hb
    exact (DFunLike.congr_fun (geometricAbelianMap_eq_at_paths x y Ibar.hom v u) z).trans
      ((hu z).trans (DFunLike.congr_fun (congrArg action he) z))
  rintro J ⟨hJ, hJ'⟩
  let Jbar := coefficientBaseChangeSchemeIso (Spec.algebraMap k K) f g J hJ
  obtain ⟨v⟩ := nonempty_fiber_iso (x ≫ Jbar.hom) y
  exact uniq J ⟨hJ, v, hJ' s a hs ha v⟩

end AnabelianGeometry.Absolute
