/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.BaseField
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricBasePoint
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.FullOuterPath
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticNaturality

/-! # The ground field of a semilinear representative of a full outer class -/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory AnabelianGeometry.ArithmeticIsomorphisms
open Nyll.NeukirchUchida

namespace AnabelianGeometry.Absolute

variable {k l A B : Type u} [Field k] [Field l] [Field A] [Field B]
    [CharZero k] [CharZero l] [Field.FG k] [Field.FG l]
    [Algebra k A] [Algebra l B] [IsSepClosure k A] [IsSepClosure l B]
    [IsAlgClosed A] [IsAlgClosed B]
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of l))
    [GeometricallyConnected f] [GeometricallyConnected g]
    {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)

/-- Any semilinear representative of the unmarked outer class lies over
the recovered field map. The arithmetic discrepancy of its fibre path
changes the lift to the closures by a Galois automorphism, which fixes
the entire ground field. -/
theorem base_eq_of_fullOuter (e : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y)) (φ : Gal(A/k) ≃ₜ* Gal(B/l))
    (hφ : ∀ z, φ (arithmeticFundamentalGroupHom k A f x z) =
      arithmeticFundamentalGroupHom l B g y (e z))
    (r : l ≃+* k) (I : X ≅ Y) (hI : I.hom ≫ changeField r g = f)
    (he : FullOuterEquiv.ofSchemeIso x y I = FullOuterEquiv.mk e) :
    base φ = r := by
  have : IsAlgClosure k A := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure l B := ⟨inferInstance, inferInstance⟩
  let u := IsAlgClosure.equivOfEquiv B A r
  have hu (c : l) : u (algebraMap l B c) = algebraMap k A (r c) :=
    IsAlgClosure.equivOfEquiv_algebraMap B A r c
  let g' := changeField r g
  obtain ⟨s, hs⟩ := exists_semilinear_path r u hu g g' rfl y y
  obtain ⟨t, ht⟩ := (FullOuterEquiv.ofSchemeIso_eq_mk_iff_exists_path x y I e).mp he
  obtain ⟨d, hd⟩ :=
    arithmeticFundamentalGroupHom_fiberIso_conjugate k A g' (x ≫ I.hom) y (t ≪≫ s)
  have hf (z : π₁ᵉᵗ(x)) :
      arithmeticFundamentalGroupHom k A g' y (continuousConjAut s (e z)) =
        d * arithmeticFundamentalGroupHom k A f x z * d⁻¹ := by
    have ht' : continuousConjAut s (e z) =
        continuousConjAut (t ≪≫ s) (fundamentalGroupHom I.hom x z) := by
      rw [ht]
      exact (Iso.trans_conjAut t s _).symm
    have hI' : I.hom ≫ g' = f := hI
    rw [ht', hd, arithmeticFundamentalGroupHom_comp, hI']
  let v := u.trans d.symm.toRingEquiv
  have hv (c : l) : v (algebraMap l B c) = algebraMap k A (r c) := by
    change d.symm (u (algebraMap l B c)) = _
    rw [hu, d.symm.commutes]
  have hconj : φ = conjugation r v hv := by
    ext γ b
    obtain ⟨z, rfl⟩ := arithmeticFundamentalGroupHom_surjective k A f x γ
    have hx := hs (e z) (u b)
    rw [hf z, ← hφ z, u.symm_apply_apply] at hx
    rw [conjugation_apply]
    apply u.injective
    change u (φ (arithmeticFundamentalGroupHom k A f x z) b) =
      u (u.symm (d (arithmeticFundamentalGroupHom k A f x z (d.symm (u b)))))
    rw [u.apply_symm_apply]
    exact hx.symm
  rw [hconj]
  exact (pointed k l A B).base_conjugation r v hv

end AnabelianGeometry.Absolute
