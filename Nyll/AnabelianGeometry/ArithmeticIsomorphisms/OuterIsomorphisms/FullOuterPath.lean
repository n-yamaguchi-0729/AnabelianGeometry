/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.FullOuterSchemeIsomorphism
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison

/-! # Full outer classes and changes of geometric points -/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory

namespace AnabelianGeometry.ArithmeticIsomorphisms.FullOuterEquiv

variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)

/-- A representative of the unmarked outer class is induced by the
scheme isomorphism with a suitable path at the target. The path absorbs
the full inner conjugator. -/
theorem ofSchemeIso_eq_mk_iff_exists_path (I : X ≅ Y) (e : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y)) :
    ofSchemeIso x y I = mk e ↔
      ∃ t : fiber (x ≫ I.hom) ≅ fiber y,
        ∀ a, e a = continuousConjAut t (fundamentalGroupHom I.hom x a) := by
  let u (s : fiber (x ≫ I.hom) ≅ fiber y) :=
    schemeIsoGroupEquiv x y I (pullbackFiberIso I.hom x ≪≫ s)
  have hu (s : fiber (x ≫ I.hom) ≅ fiber y) (a : π₁ᵉᵗ(x)) :
      u s a = s.conjAut (fundamentalGroupHom I.hom x a) := by
    dsimp only [u]
    rw [schemeIsoGroupEquiv_apply]
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  have hclass (s : fiber (x ≫ I.hom) ≅ fiber y) : ofSchemeIso x y I = mk (u s) :=
    ofSchemeIso_eq_mk x y I (pullbackFiberIso I.hom x ≪≫ s)
  constructor
  · intro h
    obtain ⟨s⟩ := nonempty_fiber_iso (x ≫ I.hom) y
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff (u s) e).mp ((hclass s).symm.trans h)
    refine ⟨s ≪≫ c.asIso, fun a ↦ ?_⟩
    change e a = (s ≪≫ c.asIso).conjAut (fundamentalGroupHom I.hom x a)
    rw [hc, hu, Iso.trans_conjAut]
    apply Aut.ext
    apply Iso.ext
    rfl
  · rintro ⟨s, hs⟩
    refine (hclass s).trans (congrArg mk ?_)
    exact ContinuousMulEquiv.ext fun a ↦ (hu s a).trans (hs a).symm

variable {Ω' Λ' : Type u} [Field Ω'] [Field Λ'] [IsSepClosed Ω'] [IsSepClosed Λ']
    {x' : Spec (.of Ω') ⟶ X} {y' : Spec (.of Λ') ⟶ Y}

/-- Repointing either fibre does not change which scheme isomorphism
induces a given unmarked comparison. -/
theorem ofSchemeIso_eq_repoint_iff (I : X ≅ Y) (s : fiber x' ≅ fiber x)
    (t : fiber y ≅ fiber y') (e : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y)) :
    ofSchemeIso x' y' I = mk (((continuousConjAut s).trans e).trans (continuousConjAut t)) ↔
      ofSchemeIso x y I = mk e := by
  let q : fiber (x' ≫ I.hom) ≅ fiber (x ≫ I.hom) :=
    (pullbackFiberIso I.hom x').symm ≪≫
      Functor.isoWhiskerLeft (FiniteEtale.pullback I.hom) s ≪≫ pullbackFiberIso I.hom x
  have hq (a : π₁ᵉᵗ(x')) : q.conjAut (fundamentalGroupHom I.hom x' a) =
      fundamentalGroupHom I.hom x (s.conjAut a) :=
    fundamentalGroupHom_conjAut I.hom x' x s a
  rw [ofSchemeIso_eq_mk_iff_exists_path, ofSchemeIso_eq_mk_iff_exists_path]
  constructor
  · rintro ⟨u, hu⟩
    let v := q.symm ≪≫ u ≪≫ t.symm
    have hv : q ≪≫ v ≪≫ t = u := by
      simp only [v, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.symm_self_id, Iso.trans_refl]
    refine ⟨v, fun a ↦ ?_⟩
    obtain ⟨z, rfl⟩ := s.conjAut.surjective a
    have hz : t.conjAut (e (s.conjAut z)) =
        u.conjAut (fundamentalGroupHom I.hom x' z) := hu z
    apply t.conjAut.injective
    change _ = t.conjAut (v.conjAut (fundamentalGroupHom I.hom x (s.conjAut z)))
    rw [hz, ← hq, ← Iso.trans_conjAut v t, ← Iso.trans_conjAut q, hv]
  · rintro ⟨v, hv⟩
    refine ⟨q ≪≫ v ≪≫ t, fun a ↦ ?_⟩
    change t.conjAut (e (s.conjAut a)) =
      (q ≪≫ v ≪≫ t).conjAut (fundamentalGroupHom I.hom x' a)
    rw [Iso.trans_conjAut, Iso.trans_conjAut, hq]
    exact congrArg t.conjAut (hv _)

end AnabelianGeometry.ArithmeticIsomorphisms.FullOuterEquiv
