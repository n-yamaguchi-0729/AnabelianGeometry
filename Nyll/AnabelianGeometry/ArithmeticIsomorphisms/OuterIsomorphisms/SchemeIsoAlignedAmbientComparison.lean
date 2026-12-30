module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.AlignedAmbientArithmeticComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison

/-!
# A single comparison at the aligned geometric and arithmetic points

The geometric path comes from the linear lift of the scheme isomorphism.
The induced arithmetic path preserves the original Galois labels and uses
the same geometric group map on original representatives.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

private theorem alignment_of_equal_base_point
    (k κ Ω : Type u) [Field k] [Field κ] [Field Ω]
    [Algebra k κ] [Algebra k Ω] [Algebra κ Ω] [IsScalarTower k κ Ω]
    [IsSepClosed κ] [IsSepClosed Ω]
    {z w : Spec (.of Ω) ⟶ Spec (.of k)} (h : z = w)
    (hz : z = ξ k Ω) (hw : w = ξ k Ω)
    (ha : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hz)).symm =
      ((nonempty_fiber_iso z (ξ k κ)).some).symm) :
    fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hw)).symm =
      ((nonempty_fiber_iso w (ξ k κ)).some).symm := by
  subst w
  exact ha

/-- A coefficient-linear scheme isomorphism at aligned geometric points
gives the same marked comparison on the original arithmetic and geometric
fundamental groups. The geometric map is the lift from the specified
ambient-field equivalence. -/
theorem exists_schemeIso_marked_geometric_ambient_comparison
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (I : X ≅ Y) (hI : I.hom ≫ g = f)
    (Ω Λ : Type u) [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    [Algebra k Ω] [Algebra k Λ] [Algebra κ Ω] [Algebra κ Λ]
    [IsScalarTower k κ Ω] [IsScalarTower k κ Λ]
    (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) f)
    (y : Spec (.of Λ) ⟶ Limits.pullback (Spec.algebraMap k κ) g)
    (a : Λ ≃ₐ[κ] Ω) :
    let A := Spec.algebraMap k κ
    let p := Limits.pullback.snd A f
    let q := Limits.pullback.snd A g
    let J := coefficientBaseChangeSchemeIso A f g I hI
    ∀ (hpt : Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫ y = x ≫ J.hom)
      (hx : (x ≫ p) ≫ f = ξ k Ω) (hy : (y ≫ q) ≫ g = ξ k Λ),
      (fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hx)).symm =
        ((nonempty_fiber_iso ((x ≫ p) ≫ f) (ξ k κ)).some).symm) →
      (fieldFiberExtensionIso k κ Λ ≪≫ (eqToIso (congrArg fiber hy)).symm =
        ((nonempty_fiber_iso ((y ≫ q) ≫ g) (ξ k κ)).some).symm) →
      let t := eqToIso (congrArg fiber hpt.symm) ≪≫
        (fiberSourceIso y (Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op)).symm
      ∃ e : OverQuotientEquiv
          (arithmeticFundamentalGroupHom k κ f (x ≫ p)).toMonoidHom
          (arithmeticFundamentalGroupHom k κ g (y ≫ q)).toMonoidHom,
        (∃ u : fiber ((x ≫ p) ≫ I.hom) ≅ fiber (y ≫ q), ∀ z,
          e.val z = continuousConjAut u (fundamentalGroupHom I.hom (x ≫ p) z)) ∧
        ∀ z : Aut (fiber x), e.val (fundamentalGroupHom p x z) =
          fundamentalGroupHom q y (continuousConjAut t (fundamentalGroupHom J.hom x z)) := by
  intro A p q J hpt hx hy hxAlign hyAlign t
  let E := Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op
  let xA := x ≫ p
  let yA := y ≫ q
  let xY := x ≫ J.hom
  have hJ : J.hom ≫ q = p ≫ I.hom := coefficientBaseChangeSchemeIso_snd A f g I hI
  have hcomm : xA ≫ I.hom = xY ≫ q := by
    change (x ≫ p) ≫ I.hom = (x ≫ J.hom) ≫ q
    rw [Category.assoc, Category.assoc, hJ]
  have htarget : E.hom ≫ yA = xY ≫ q :=
    (Category.assoc E.hom y q).symm.trans (congrArg (· ≫ q) hpt)
  have htarget' : E.hom ≫ yA = xA ≫ I.hom := htarget.trans hcomm.symm
  let R := fiberSourceIso yA E ≪≫ eqToIso (congrArg fiber htarget)
  let C := eqToIso (congrArg fiber hcomm)
  let u := C ≪≫ R.symm
  have hPath : u.symm = fiberSourceIso yA E ≪≫ eqToIso (congrArg fiber htarget') := by
    change (C ≪≫ R.symm).symm = _
    rw [Iso.trans_symm, Iso.symm_symm_eq]
    change (fiberSourceIso yA E ≪≫ eqToIso (congrArg fiber htarget)) ≪≫
      eqToIso (congrArg fiber hcomm.symm) = _
    rw [Iso.trans_assoc, eqToIso_trans]
  have hbase : (xA ≫ I.hom) ≫ g = xA ≫ f := by rw [Category.assoc, hI]
  have hx' : (xA ≫ I.hom) ≫ g = ξ k Ω := hbase.trans hx
  have hxAlign' := alignment_of_equal_base_point k κ Ω hbase.symm hx hx' hxAlign
  let d := FullOuterEquiv.schemeIsoGroupEquiv xA yA I (pullbackFiberIso I.hom xA ≪≫ u)
  have hd (z : Aut (fiber xA)) :
      d z = continuousConjAut u (fundamentalGroupHom I.hom xA z) := by
    rw [FullOuterEquiv.schemeIsoGroupEquiv_apply]
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  have hlabel (z : Aut (fiber xA)) :
      arithmeticFundamentalGroupHom k κ g yA (d z) =
        arithmeticFundamentalGroupHom k κ f xA z := by
    let w := fundamentalGroupHom I.hom xA z
    have hh := arithmeticFundamentalGroupHom_aligned_source_path k κ
      g yA (xA ≫ I.hom) a htarget' hy hx' hyAlign hxAlign' (u.conjAut w)
    change arithmeticFundamentalGroupHom k κ g (xA ≫ I.hom)
      ((fiberSourceIso yA E ≪≫ eqToIso (congrArg fiber htarget')).conjAut (u.conjAut w)) =
      arithmeticFundamentalGroupHom k κ g yA (u.conjAut w) at hh
    rw [← hPath, show u.symm.conjAut (u.conjAut w) = w from u.conjAut.symm_apply_apply w] at hh
    rw [hd z]
    exact hh.symm.trans (by
      change arithmeticFundamentalGroupHom k κ g (xA ≫ I.hom)
        (fundamentalGroupHom I.hom xA z) = _
      rw [arithmeticFundamentalGroupHom_comp, hI])
  refine ⟨⟨d, hlabel⟩, ⟨u, hd⟩, ?_⟩
  intro z
  let S := fiberSourceIso y E ≪≫ eqToIso (congrArg fiber hpt)
  have hS : S.symm = t := by
    change (fiberSourceIso y E ≪≫ eqToIso (congrArg fiber hpt)).symm = _
    rw [Iso.trans_symm]
    rfl
  let w := fundamentalGroupHom J.hom x z
  have hproj : R.conjAut (fundamentalGroupHom q y (S.symm.conjAut w)) =
      fundamentalGroupHom q xY w := by
    have h := fundamentalGroupHom_source_path_conj q y xY E hpt htarget (S.symm.conjAut w)
    change R.conjAut (fundamentalGroupHom q y (S.symm.conjAut w)) =
      fundamentalGroupHom q xY (S.conjAut (S.symm.conjAut w)) at h
    have hw : S.conjAut (S.symm.conjAut w) = w := S.conjAut.apply_symm_apply w
    exact h.trans (congrArg (fundamentalGroupHom q xY) hw)
  have hstep : C.conjAut (fundamentalGroupHom I.hom xA (fundamentalGroupHom p x z)) =
      fundamentalGroupHom q xY w :=
    conjugation_fundamentalGroupHom_commuting_square p q J.hom I.hom hJ x z
  rw [hd, ← hS]
  change (C ≪≫ R.symm).conjAut (fundamentalGroupHom I.hom xA (fundamentalGroupHom p x z)) =
    fundamentalGroupHom q y (S.symm.conjAut w)
  rw [Iso.trans_conjAut, hstep, ← hproj]
  exact R.conjAut.symm_apply_apply _

end AnabelianGeometry.ArithmeticIsomorphisms
