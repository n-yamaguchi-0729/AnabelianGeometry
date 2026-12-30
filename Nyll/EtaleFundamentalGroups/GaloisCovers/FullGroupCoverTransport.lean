/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteQuotientRealization
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.ProCGroups.Abelian.FirstCoverCovariance
public import Nyll.ProCGroups.Profinite.OpenSubgroups
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Actual arbitrary Galois covers transported by a full fundamental-group isomorphism

Starting with any actual source Galois cover and its chosen geometric point,
the full original group isomorphism constructs a target Galois cover, a
geometric lift, and an isomorphism of the original covering groups. The
inclusion square is literal, and matching deck transformations have exactly
matching full ambient labels. No solvability restriction is put on the cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

universe u

variable {S T : Scheme.{u}} [ConnectedSpace S] [ConnectedSpace T]
  {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']

/-- A full fundamental-group isomorphism transports every actual source
Galois cover. The new cover, geometric lift, full covering-group comparison,
and matching actual deck transformations are all constructed. -/
theorem exists_galoisCover_fullEquiv_deckEquiv
    (A : FiniteEtale S) [IsGalois A] (x : Spec (.of Ω) ⟶ A.left)
    (yi : Spec (.of Ω') ⟶ T) (e : π₁ᵉᵗ(x ≫ (show A.left ⟶ S from A.hom)) ≃ₜ* π₁ᵉᵗ(yi)) :
    ∃ (B : FiniteEtale T) (_ : IsGalois B)
      (y : Spec (.of Ω') ⟶ B.left) (hy : y ≫ (show B.left ⟶ T from B.hom) = yi)
      (r : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y)),
      (∀ z, pointedFundamentalGroupHom (show B.left ⟶ T from B.hom) y yi hy (r z) =
        e (fundamentalGroupHom (show A.left ⟶ S from A.hom) x z)) ∧
      ∃ θ : Aut A ≃* Aut B, ∀ σ : Aut A, ∃ g : π₁ᵉᵗ(x ≫ (show A.left ⟶ S from A.hom)),
        (fiber (x ≫ (show A.left ⟶ S from A.hom))).map σ.asIso.hom (liftedFiberPoint A x) =
          g • liftedFiberPoint A x ∧
        (fiber yi).map (θ σ).asIso.hom
            ((fiberObjEquivHom yi B).symm (Over.homMk y hy)) =
          e g • ((fiberObjEquivHom yi B).symm (Over.homMk y hy)) := by
  let xi := x ≫ (show A.left ⟶ S from A.hom)
  let a := liftedFiberPoint A x
  let N : OpenNormalSubgroup π₁ᵉᵗ(xi) :=
    { toOpenSubgroup := ⟨MulAction.stabilizer π₁ᵉᵗ(xi) a, stabilizer_isOpen _ a⟩
      isNormal' := stabilizer_normal_of_isGalois (fiber xi) A a }
  let M : OpenNormalSubgroup π₁ᵉᵗ(yi) :=
    ProCGroups.OpenNormalSubgroup.comap
      e.symm.toMulEquiv.toMonoidHom e.symm.continuous_toFun N
  obtain ⟨B, hB, b, hb⟩ :=
    exists_galois_object_point_stabilizer_eq_any_universe (fiber yi) M
  let : IsGalois B := hB
  let y : Spec (.of Ω') ⟶ B.left := (fiberObjEquivHom yi B b).left
  have hy : y ≫ (show B.left ⟶ T from B.hom) = yi := (fiberObjEquivHom yi B b).w
  have hlift : (fiberObjEquivHom yi B).symm (Over.homMk y hy) = b := by
    apply (fiberObjEquivHom yi B).injective
    rw [Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    rfl
  have hstab :
      (hy ▸ MulAction.stabilizer π₁ᵉᵗ(y ≫ (show B.left ⟶ T from B.hom))
        (liftedFiberPointOverComposite B y)) = M.toSubgroup := by
    rw [transported_stabilizer_liftedFiberPointOverComposite B y hy, hlift, hb]
  obtain ⟨eB, heB⟩ : ∃ eB : π₁ᵉᵗ(y) ≃ₜ* M.toSubgroup,
      ∀ z, (eB z : π₁ᵉᵗ(yi)) =
        pointedFundamentalGroupHom (show B.left ⟶ T from B.hom) y yi hy z := by
    rw [← hstab]
    refine ⟨fundamentalGroupEquivStabilizerOfLiftOfEq B y hy, ?_⟩
    intro z
    exact (fundamentalGroupEquivStabilizerOfLiftOfEq_coe B y hy z).trans
      (pointedFundamentalGroupHom_apply (show B.left ⟶ T from B.hom) y yi hy z).symm
  let eA : π₁ᵉᵗ(x) ≃ₜ* N.toSubgroup := fundamentalGroupEquivStabilizerOfLift A x
  have heA (z : π₁ᵉᵗ(x)) :
      (eA z : π₁ᵉᵗ(xi)) = fundamentalGroupHom (show A.left ⟶ S from A.hom) x z :=
    fundamentalGroupEquivStabilizerOfLift_coe A x z
  let eN : N.toSubgroup ≃ₜ* M.toSubgroup :=
    subgroupEquivOfMem e N.toSubgroup M.toSubgroup (by
      intro g
      change g ∈ N ↔ e.symm (e g) ∈ N
      rw [e.symm_apply_apply])
  let r := eA.trans (eN.trans eB.symm)
  have hr (z : π₁ᵉᵗ(x)) : pointedFundamentalGroupHom (show B.left ⟶ T from B.hom) y yi hy (r z) =
      e (fundamentalGroupHom (show A.left ⟶ S from A.hom) x z) := by
    calc
      pointedFundamentalGroupHom (show B.left ⟶ T from B.hom) y yi hy (r z) =
          (eB (r z)).val := (heB _).symm
      _ = (eN (eA z)).val := congrArg Subtype.val (eB.apply_symm_apply (eN (eA z)))
      _ = e (fundamentalGroupHom (show A.left ⟶ S from A.hom) x z) := congrArg e (heA z)
  have ha : MulAction.stabilizer π₁ᵉᵗ(xi) a =
      N.toSubgroup.comap (MonoidHom.id π₁ᵉᵗ(xi)) := rfl
  have hb' : MulAction.stabilizer π₁ᵉᵗ(yi) b =
      N.toSubgroup.comap e.symm.toMulEquiv.toMonoidHom := hb
  have hN : N.toSubgroup.Normal := N.isNormal'
  obtain ⟨θ, hθ⟩ := exists_deckEquiv_of_common_quotient xi yi A inferInstance a B hB b
    N.toSubgroup (MonoidHom.id π₁ᵉᵗ(xi)) e.symm.toMulEquiv.toMonoidHom
    Function.surjective_id e.symm.surjective ha hb'
  refine ⟨B, hB, y, hy, r, hr, θ, ?_⟩
  intro σ
  obtain ⟨g, h, hg, hh, hgh⟩ := hθ σ
  have hhg : h = e g := by
    have := congrArg e hgh
    change e g = e (e.symm h) at this
    exact (this.trans (e.apply_symm_apply h)).symm
  refine ⟨g, hg, ?_⟩
  rw [hlift, ← hhg]
  exact hh

/-- A literal full covering-group square determines actual matching deck
transformations at the displayed geometric points. The equality of ambient
labels is deduced from the original inclusions, not supplied separately. -/
theorem exists_deckEquiv_of_full_pointed_group_square
    (A : FiniteEtale S) [IsGalois A] (B : FiniteEtale T) [IsGalois B]
    (x : Spec (.of Ω) ⟶ A.left) (y : Spec (.of Ω') ⟶ B.left)
    (e : π₁ᵉᵗ(x ≫ (show A.left ⟶ S from A.hom)) ≃ₜ* π₁ᵉᵗ(y ≫ (show B.left ⟶ T from B.hom)))
    (r : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y))
    (hr : ∀ z, fundamentalGroupHom (show B.left ⟶ T from B.hom) y (r z) =
      e (fundamentalGroupHom (show A.left ⟶ S from A.hom) x z)) :
    ∃ θ : Aut A ≃* Aut B, ∀ σ : Aut A, ∃ g : π₁ᵉᵗ(x ≫ (show A.left ⟶ S from A.hom)),
      (fiber (x ≫ (show A.left ⟶ S from A.hom))).map σ.asIso.hom (liftedFiberPoint A x) =
        g • liftedFiberPoint A x ∧
      (fiber (y ≫ (show B.left ⟶ T from B.hom))).map (θ σ).asIso.hom (liftedFiberPoint B y) =
        e g • liftedFiberPoint B y := by
  let a := liftedFiberPoint A x
  let b := liftedFiberPoint B y
  let N := MulAction.stabilizer π₁ᵉᵗ(x ≫ (show A.left ⟶ S from A.hom)) a
  let M := MulAction.stabilizer π₁ᵉᵗ(y ≫ (show B.left ⟶ T from B.hom)) b
  let : N.Normal := stabilizer_normal_of_isGalois (fiber (x ≫ (show A.left ⟶ S from A.hom))) A a
  let eA : π₁ᵉᵗ(x) ≃ₜ* N := fundamentalGroupEquivStabilizerOfLift A x
  let eB : π₁ᵉᵗ(y) ≃ₜ* M := fundamentalGroupEquivStabilizerOfLift B y
  let s := eA.symm.trans (r.trans eB)
  have hs (n : N) : (s n).val = e n.val := by
    change (eB (r (eA.symm n))).val = e n.val
    rw [fundamentalGroupEquivStabilizerOfLift_coe, hr]
    apply congrArg e
    exact (fundamentalGroupEquivStabilizerOfLift_coe A x (eA.symm n)).symm.trans
      (congrArg Subtype.val (eA.apply_symm_apply n))
  have hmem (g : π₁ᵉᵗ(x ≫ (show A.left ⟶ S from A.hom))) : e g ∈ M ↔ g ∈ N := by
    constructor
    · intro hg
      let n := s.symm ⟨e g, hg⟩
      have hn : e n.val = e g := (hs n).symm.trans
        (congrArg Subtype.val (s.apply_symm_apply ⟨e g, hg⟩))
      exact e.injective hn ▸ n.property
    · intro hg
      exact (hs ⟨g, hg⟩) ▸ (s ⟨g, hg⟩).property
  have hb : M = N.comap e.symm.toMulEquiv.toMonoidHom := by
    ext h
    change h ∈ M ↔ e.symm h ∈ N
    simpa only [e.apply_symm_apply] using hmem (e.symm h)
  obtain ⟨θ, hθ⟩ := exists_deckEquiv_of_common_quotient
    (x ≫ (show A.left ⟶ S from A.hom)) (y ≫ (show B.left ⟶ T from B.hom))
    A inferInstance a B inferInstance b
    N (MonoidHom.id _) e.symm.toMulEquiv.toMonoidHom
    Function.surjective_id e.symm.surjective rfl hb
  refine ⟨θ, ?_⟩
  intro σ
  obtain ⟨g, h, hg, hh, hgh⟩ := hθ σ
  have hhg : h = e g := by
    have hlabels := congrArg e hgh
    change e g = e (e.symm h) at hlabels
    exact (hlabels.trans (e.apply_symm_apply h)).symm
  exact ⟨g, hg, hh.trans (congrArg (fun h => h • b) hhg)⟩

/-- The actual cover transported by a full group isomorphism may be repointed
at any of its geometric points, including its own function-field closure.
The base comparison is induced from the cover comparison, preserving the
literal full-group inclusion and actual ambient deck labels simultaneously. -/
theorem exists_galoisCover_fullEquiv_at_any_point
    (A : FiniteEtale S) [IsGalois A] (x : Spec (.of Ω) ⟶ A.left)
    (yi : Spec (.of Ω') ⟶ T) (e : π₁ᵉᵗ(x ≫ (show A.left ⟶ S from A.hom)) ≃ₜ* π₁ᵉᵗ(yi)) :
    ∃ (B : FiniteEtale T) (_ : IsGalois B),
      ∀ (L : Type u) [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ B.left),
        ∃ s : fiber (z ≫ (show B.left ⟶ T from B.hom)) ≅ fiber yi,
          ∃ r : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(z),
            (∀ g, fundamentalGroupHom (show B.left ⟶ T from B.hom) z (r g) =
              (e.trans (continuousConjAut s).symm)
                (fundamentalGroupHom (show A.left ⟶ S from A.hom) x g)) ∧
            ∃ θ : Aut A ≃* Aut B, ∀ σ : Aut A, ∃ g : π₁ᵉᵗ(x ≫ (show A.left ⟶ S from A.hom)),
              (fiber (x ≫ (show A.left ⟶ S from A.hom))).map σ.asIso.hom (liftedFiberPoint A x) =
                g • liftedFiberPoint A x ∧
              (fiber (z ≫ (show B.left ⟶ T from B.hom))).map
                  (θ σ).asIso.hom (liftedFiberPoint B z) =
                (e.trans (continuousConjAut s).symm) g • liftedFiberPoint B z := by
  obtain ⟨B, hB, y, hy, r₀, hr₀, _, _⟩ := exists_galoisCover_fullEquiv_deckEquiv A x yi e
  let : IsGalois B := hB
  let : ConnectedSpace B.left := connectedSpace_left_of_isConnected B
  refine ⟨B, hB, ?_⟩
  intro L hL hsep z
  obtain ⟨t⟩ := nonempty_fiber_iso z y
  let u : fiber (z ≫ (show B.left ⟶ T from B.hom)) ≅ fiber (y ≫ (show B.left ⟶ T from B.hom)) :=
    (pullbackFiberIso (show B.left ⟶ T from B.hom) z).symm ≪≫
      Functor.isoWhiskerLeft (pullback (show B.left ⟶ T from B.hom)) t ≪≫
        pullbackFiberIso (show B.left ⟶ T from B.hom) y
  let s : fiber (z ≫ (show B.left ⟶ T from B.hom)) ≅ fiber yi := u ≪≫ eqToIso (congrArg fiber hy)
  let b := continuousConjAut s
  let c := continuousConjAut t
  have hcast {p p' : Spec (.of Ω') ⟶ T} (hp : p = p') (g : π₁ᵉᵗ(p)) :
      (eqToIso (congrArg fiber hp)).conjAut g = hp ▸ g := by
    cases hp
    rfl
  have hnat (g : π₁ᵉᵗ(z)) : b (fundamentalGroupHom (show B.left ⟶ T from B.hom) z g) =
      pointedFundamentalGroupHom (show B.left ⟶ T from B.hom) y yi hy (c g) := by
    change (u ≪≫ eqToIso (congrArg fiber hy)).conjAut
      (fundamentalGroupHom (show B.left ⟶ T from B.hom) z g) = _
    rw [Iso.trans_conjAut]
    rw [show u.conjAut (fundamentalGroupHom (show B.left ⟶ T from B.hom) z g) =
        fundamentalGroupHom (show B.left ⟶ T from B.hom) y (t.conjAut g) from
      fundamentalGroupHom_conjAut (show B.left ⟶ T from B.hom) z y t g]
    exact (hcast hy _).trans
      (pointedFundamentalGroupHom_apply (show B.left ⟶ T from B.hom) y yi hy (c g)).symm
  let r := r₀.trans c.symm
  have hr (g : π₁ᵉᵗ(x)) : fundamentalGroupHom (show B.left ⟶ T from B.hom) z (r g) =
      (e.trans b.symm) (fundamentalGroupHom (show A.left ⟶ S from A.hom) x g) := by
    apply b.injective
    rw [hnat]
    change pointedFundamentalGroupHom (show B.left ⟶ T from B.hom) y yi hy (c (c.symm (r₀ g))) =
      b (b.symm (e (fundamentalGroupHom (show A.left ⟶ S from A.hom) x g)))
    rw [c.apply_symm_apply, b.apply_symm_apply]
    exact hr₀ g
  exact ⟨s, r, hr, exists_deckEquiv_of_full_pointed_group_square A B x z (e.trans b.symm) r hr⟩

end AlgebraicGeometry.FiniteEtale
