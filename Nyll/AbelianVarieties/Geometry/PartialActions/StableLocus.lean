/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
public import Mathlib.Topology.KrullDimension
public import Mathlib.Tactic.Set
public import Nyll.AbelianVarieties.Geometry.GroupLaw
public import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
public import Nyll.SchemeTheory.LocalGeometry.Normality
public import Nyll.AbelianVarieties.Geometry.PartialActions.Basic
public import Nyll.AbelianVarieties.Geometry.PartialActions.Maximality
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
public import Nyll.SchemeTheory.Morphisms.AffineCompactification
public import Nyll.SchemeTheory.LocalGeometry.Dimension
public import Nyll.SchemeTheory.LocalGeometry.Points
public import Nyll.SchemeTheory.Morphisms.ValuativeProperness
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Stable boundary loci of partial group actions

Construct an invariant swept divisor with a rational point at which the identity acts.
Normalize a proper model and transport codimension-one boundary points to obtain a
compatible partial action with a stable boundary. Existing action calculus, normality,
and smooth integrality results provide the underlying structures.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian TopologicalSpace
open CategoryTheory.Limits hiding pair
open GoodReductionJacobian.PartialAction Topology
open SchemeTheory.ValuativeProperness.NormalCompactification
  (isIso_stalkMap_of_isIso_morphismRestrict)
open
  AbelianVarieties.NOSProofs.PartialActionTransport.GoodReductionJacobian.PartialAction.OpTransport
  (geometricallyIrreducible)

universe u

section
namespace AbelianVarieties.NOSProofs.StableLocus

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits hiding pair
open _root_.AlgebraicGeometry
open _root_.NeronModelInfra
open _root_.GoodReductionJacobian
open Topology

noncomputable section

namespace SweptDivisor

open
  AbelianVarieties.NOSProofs.PartialActionLaws.GoodReductionJacobian.PartialAction.ActionLaws
  (comp_comp)
open
  AbelianVarieties.NOSProofs.PartialActionTransport.GoodReductionJacobian.PartialAction.OpTransport
  (geometricallyIrreducible)
open AbelianVarieties.NOSProofs.PartialActionTransport.GoodReductionJacobian.PartialAction
open _root_.GoodReductionJacobian.PartialAction
open _root_.GoodReductionJacobian

section Incidence

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  (L : RelativeGroupLaw k f)
  {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} (a : PartialAction k f p)

/-- The incidence scheme of a group element and a defined action. -/
abbrev R : Scheme.{u} := pullback (pullback.snd f p) a.hom

/-- The structure morphism of the incidence scheme. -/
abbrev tR : R a ⟶ Spec (CommRingCat.of k) :=
  pullback.snd (pullback.snd f p) a.hom ≫ a.domain.ι ≫ pullback.snd f p ≫ p

/-- The group coordinate of the second action. -/
def γR : SchemeHomOver (tR a) f :=
  ⟨pullback.fst (pullback.snd f p) a.hom ≫ pullback.fst f p, by
    simp only [tR, Category.assoc]
    rw [pullback.condition, ← Category.assoc, pullback.condition, Category.assoc, a.hom_comp]⟩

/-- The group coordinate of the initially defined action. -/
def δR : SchemeHomOver (tR a) f :=
  ⟨pullback.snd (pullback.snd f p) a.hom ≫ a.domain.ι ≫ pullback.fst f p, by
    simp only [tR, Category.assoc, pullback.condition]⟩

/-- The initial model coordinate in the incidence scheme. -/
def xR : SchemeHomOver (tR a) p :=
  ⟨pullback.snd (pullback.snd f p) a.hom ≫ a.domain.ι ≫ pullback.snd f p, by
    simp only [tR, Category.assoc]⟩

theorem pair_δR_xR : pair (δR a) (xR a) = pullback.snd (pullback.snd f p) a.hom ≫ a.domain.ι := by
  exact pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm)
    ((pullback.lift_snd _ _ _).trans (Category.assoc _ _ _).symm)

theorem defined_δR_xR : a.Defined (δR a) (xR a) := by
  rintro _ ⟨r, rfl⟩
  rw [pair_δR_xR, Scheme.Hom.comp_apply]
  exact (pullback.snd (pullback.snd f p) a.hom r).property

theorem pair_γR_act : pair (γR a) (a.act (δR a) (xR a) (defined_δR_xR a)) =
    pullback.fst (pullback.snd f p) a.hom := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst]; rfl
  · rw [pullback.lift_snd, act_coe,
      a.liftDom_eq _ _ _ _ (pair_δR_xR a).symm, pullback.condition]

/-- The open incidence locus on which the second action is defined. -/
abbrev T₁ : (R a).Opens := pullback.fst (pullback.snd f p) a.hom ⁻¹ᵁ a.domain

/-- The structure morphism of the locus with two defined actions. -/
abbrev t₁ : (T₁ a : Scheme.{u}) ⟶ Spec (CommRingCat.of k) := (T₁ a).ι ≫ tR a

/-- The second group coordinate restricted to the incidence open. -/
abbrev γ₁ : SchemeHomOver (t₁ a) f := GoodReductionJacobian.schemeHomOverComp (T₁ a).ι rfl (γR a)
/-- The first group coordinate restricted to the incidence open. -/
abbrev δ₁ : SchemeHomOver (t₁ a) f := GoodReductionJacobian.schemeHomOverComp (T₁ a).ι rfl (δR a)
/-- The model coordinate restricted to the incidence open. -/
abbrev x₁ : SchemeHomOver (t₁ a) p := GoodReductionJacobian.schemeHomOverComp (T₁ a).ι rfl (xR a)

theorem defined₁ : a.Defined (δ₁ a) (x₁ a) := defined_comp a _ _ _ _ (defined_δR_xR a)

theorem pair_γ₁_act₁ : pair (γ₁ a) (a.act (δ₁ a) (x₁ a) (defined₁ a)) =
    (T₁ a).ι ≫ pullback.fst (pullback.snd f p) a.hom := by
  rw [act_comp a (T₁ a).ι rfl _ _ (defined_δR_xR a), pair_precomp, pair_γR_act]

theorem defined₂ : a.Defined (γ₁ a) (a.act (δ₁ a) (x₁ a) (defined₁ a)) := by
  unfold Defined
  rw [pair_γ₁_act₁]
  rintro _ ⟨z, rfl⟩
  exact z.property

end Incidence

section Involution

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))

/-- The product containing two group coordinates and one model coordinate. -/
abbrev Q : Scheme.{u} := pullback f (pullback.snd f p ≫ p)

/-- The structure morphism of the triple product. -/
abbrev tQ : Q f p ⟶ Spec (CommRingCat.of k) :=
  pullback.snd f (pullback.snd f p ≫ p) ≫ pullback.snd f p ≫ p

/-- The first group coordinate of the triple product. -/
def γQ : SchemeHomOver (tQ f p) f :=
  ⟨pullback.fst f (pullback.snd f p ≫ p), by rw [pullback.condition]⟩

/-- The second group coordinate of the triple product. -/
def δQ : SchemeHomOver (tQ f p) f :=
  GoodReductionJacobian.schemeHomOverComp (pullback.snd f (pullback.snd f p ≫ p)) rfl
    (⟨pullback.fst f p, pullback.condition⟩ : SchemeHomOver (pullback.snd f p ≫ p) f)

/-- The model coordinate of the triple product. -/
def xQ : SchemeHomOver (tQ f p) p :=
  GoodReductionJacobian.schemeHomOverComp (pullback.snd f (pullback.snd f p ≫ p)) rfl
    (⟨pullback.snd f p, rfl⟩ : SchemeHomOver (pullback.snd f p ≫ p) p)

theorem pair_δQ_xQ : pair (δQ f p) (xQ f p) = pullback.snd f (pullback.snd f p ≫ p) :=
  pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- Package the last two coordinates as one relative point. -/
def tailPoint {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (d : SchemeHomOver t f)
    (x : SchemeHomOver t p) : SchemeHomOver t (pullback.snd f p ≫ p) :=
  ⟨pair d x, (pullback.lift_snd_assoc _ _ _ _).trans x.property⟩

/-- The involution sending the group pair to its inverse and product. -/
def ν : Q f p ⟶ Q f p :=
  pair (L.inv _ (γQ f p)) (tailPoint f p (L.mul _ (γQ f p) (δQ f p)) (xQ f p))

theorem ν_fst : ν f L p ≫ pullback.fst f _ = (L.inv (tQ f p) (γQ f p)).val :=
  pullback.lift_fst _ _ _

theorem ν_snd : ν f L p ≫ pullback.snd f _ = pair (L.mul (tQ f p) (γQ f p) (δQ f p)) (xQ f p) :=
  pullback.lift_snd _ _ _

theorem ν_snd_snd : ν f L p ≫ pullback.snd f _ ≫ pullback.snd f p =
    pullback.snd f _ ≫ pullback.snd f p := by
  rw [← Category.assoc, ν_snd, pullback.lift_snd]; rfl

theorem ν_tQ : ν f L p ≫ tQ f p = tQ f p := by
  exact (pullback.lift_snd_assoc _ _ _ _).trans
    (tailPoint f p (L.mul _ (γQ f p) (δQ f p)) (xQ f p)).property

theorem comp_ν_γQ : GoodReductionJacobian.schemeHomOverComp (ν f L p) (ν_tQ f L p) (γQ f p) =
    L.inv (tQ f p) (γQ f p) :=
  Subtype.ext (ν_fst f L p)

theorem comp_ν_δQ : GoodReductionJacobian.schemeHomOverComp (ν f L p) (ν_tQ f L p) (δQ f p) =
    L.mul (tQ f p) (γQ f p) (δQ f p) := by
  exact Subtype.ext ((Category.assoc _ _ _).symm.trans
    (((ν_snd f L p) =≫ pullback.fst f p).trans (pullback.lift_fst _ _ _)))

theorem comp_ν_xQ : GoodReductionJacobian.schemeHomOverComp (ν f L p) (ν_tQ f L p) (xQ f p) =
    xQ f p := Subtype.ext (ν_snd_snd f L p)

/-- Test a candidate for the translated triple by its two projections. -/
private theorem translate_eq {T : Scheme.{u}} {t : T ⟶ Spec (.of k)}
    (z : T ⟶ Q f p) (hz : z ≫ tQ f p = t) (w : T ⟶ Q f p)
    (first : w ≫ pullback.fst f _ =
      (L.inv t (GoodReductionJacobian.schemeHomOverComp z hz (γQ f p))).val)
    (last : w ≫ pullback.snd f _ =
      pair (L.mul t (GoodReductionJacobian.schemeHomOverComp z hz (γQ f p))
        (GoodReductionJacobian.schemeHomOverComp z hz (δQ f p)))
        (GoodReductionJacobian.schemeHomOverComp z hz (xQ f p))) :
    w = z ≫ ν f L p := by
  apply pullback.hom_ext
  · rw [Category.assoc, ν_fst, first, ← L.inv_natural]
    rfl
  · rw [Category.assoc, ν_snd, last, ← L.mul_natural, pair_precomp]

theorem ν_ν : ν f L p ≫ ν f L p = 𝟙 _ := by
  symm
  refine translate_eq f L p _ (ν_tQ f L p) _ ?_ ?_
  · let _ := L.pointGroup (tQ f p)
    have twice : L.inv _ (L.inv _ (γQ f p)) = γQ f p := _root_.inv_inv _
    rw [comp_ν_γQ, twice, Category.id_comp]
    rfl
  · rw [comp_ν_γQ, comp_ν_δQ, comp_ν_xQ, ← L.mul_assoc, L.inv_mul_cancel, L.one_mul,
      pair_δQ_xQ, Category.id_comp]

/-- The involution preserves the base projection, so the generic point and
its image specialize to one another. -/
theorem fixed_generic {Ξ : ↥(Q f p)} {Z : Set P}
    (hΞ : closure ({Ξ} : Set ↥(Q f p)) =
      (pullback.snd f (pullback.snd f p ≫ p) ≫ pullback.snd f p).base ⁻¹' Z) :
    ν f L p Ξ = Ξ := by
  have h : Ξ ⤳ ν f L p Ξ := by
    rw [specializes_iff_mem_closure, hΞ, Set.mem_preimage, ← Scheme.Hom.comp_apply,
      ν_snd_snd, ← Set.mem_preimage, ← hΞ]
    exact subset_closure rfl
  have back := h.map (ν f L p).continuous
  rw [← Scheme.Hom.comp_apply, ν_ν] at back
  exact (back.antisymm h).eq

end Involution

section Transport

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
  (a : PartialAction k f p)

/-- The open embedding from the incidence scheme into the triple product. -/
def j : R a ⟶ Q f p :=
  (pullbackLeftPullbackSndIso f p a.hom).hom ≫
    pullback.map f (a.hom ≫ p) f (pullback.snd f p ≫ p) (𝟙 G) a.domain.ι (𝟙 _)
      (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, a.hom_comp])

scoped instance : IsOpenImmersion (j f p a) := by
  unfold j; infer_instance

theorem j_fst : j f p a ≫ pullback.fst f _ = pullback.fst _ _ ≫ pullback.fst f p := by
  unfold j
  rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackLeftPullbackSndIso_hom_fst,
    Category.comp_id]

theorem j_snd : j f p a ≫ pullback.snd f _ = pullback.snd _ _ ≫ a.domain.ι := by
  unfold j
  rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullbackLeftPullbackSndIso_hom_snd]

theorem j_tQ : j f p a ≫ tQ f p = tR a := by
  change j f p a ≫ pullback.snd f _ ≫ pullback.snd f p ≫ p = _
  rw [← Category.assoc, j_snd, Category.assoc]

theorem range_j : Set.range (j f p a).base = (pullback.snd f (pullback.snd f p ≫ p)).base ⁻¹'
    a.domain := by
  unfold j
  rw [Scheme.Hom.comp_base, TopCat.coe_comp,
    (ConcreteCategory.bijective_of_isIso (pullbackLeftPullbackSndIso f p
      a.hom).hom.base).2.range_comp,
    Scheme.Pullback.range_map]
  simp only [Scheme.Hom.id_base, TopCat.hom_id, ContinuousMap.coe_id, Set.range_id,
    Set.preimage_univ, Scheme.Opens.range_ι, Set.univ_inter]

theorem comp_j_γQ : GoodReductionJacobian.schemeHomOverComp (j f p a) (j_tQ f p a) (γQ f p) = γR a
    :=
  Subtype.ext (j_fst f p a)

theorem comp_j_δQ : GoodReductionJacobian.schemeHomOverComp (j f p a) (j_tQ f p a) (δQ f p) = δR a
    := by
  apply Subtype.ext
  change j f p a ≫ pullback.snd f _ ≫ pullback.fst f p =
    pullback.snd _ _ ≫ a.domain.ι ≫ pullback.fst
    f p
  rw [← Category.assoc, j_snd, Category.assoc]

theorem comp_j_xQ : GoodReductionJacobian.schemeHomOverComp (j f p a) (j_tQ f p a) (xQ f p) = xR a
    := by
  apply Subtype.ext
  change j f p a ≫ pullback.snd f _ ≫ pullback.snd f p =
    pullback.snd _ _ ≫ a.domain.ι ≫ pullback.snd
    f p
  rw [← Category.assoc, j_snd, Category.assoc]

variable {hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)}

/-- The inverse group element paired with the composed action. -/
def Ψ (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)) : (T₁ a : Scheme.{u}) ⟶ pullback f p :=
  pair (L.inv (t₁ a) (γ₁ a)) (a.act _ _ hd₃)

/-- The incidence morphism induced by applying the inverse group element. -/
def ω (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)) : (T₁ a : Scheme.{u}) ⟶ R a :=
  pullback.lift (Ψ f L p a hd₃) (a.liftDom _ _ hd₃) (by rw [Ψ, pullback.lift_snd, act_coe])

theorem ω_fst (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)) :
    ω f L p a hd₃ ≫ pullback.fst _ _ = Ψ f L p a hd₃ := pullback.lift_fst _ _ _

theorem ω_snd (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)) :
    ω f L p a hd₃ ≫ pullback.snd _ _ = a.liftDom _ _ hd₃ := pullback.lift_snd _ _ _

theorem ι_j_tQ : ((T₁ a).ι ≫ j f p a) ≫ tQ f p = t₁ a := by
  rw [Category.assoc, j_tQ]

theorem ω_j (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)) :
    ω f L p a hd₃ ≫ j f p a = ((T₁ a).ι ≫ j f p a) ≫ ν f L p := by
  refine translate_eq f L p _ (ι_j_tQ f p a) _ ?_ ?_
  · rw [← comp_comp (T₁ a).ι rfl (j f p a) (j_tQ f p a), comp_j_γQ,
      Category.assoc, j_fst, ← Category.assoc, ω_fst, Ψ, pullback.lift_fst]
  · simp only [← comp_comp (T₁ a).ι rfl (j f p a) (j_tQ f p a), comp_j_γQ, comp_j_δQ,
      comp_j_xQ, Category.assoc, j_snd]
    rw [← Category.assoc, ω_snd, liftDom_ι]

end Transport

section Generic

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
  (a : PartialAction k f p)

theorem generic_incidence [GeometricallyIrreducible f] [LocallyOfFiniteType f]
    [LocallyOfFiniteType p]
    (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a))
    {w : P} {ζ ζ' : ↥(pullback f p)} (hζ : ζ ∈ a.domain)
    (hζcl : closure ({ζ} : Set ↥(pullback f p)) = (pullback.snd f p).base ⁻¹' closure {w})
    (hζ' : ζ' ∈ a.domain)
    (hζ'cl : closure ({ζ'} : Set ↥(pullback f p)) =
      (pullback.snd f p).base ⁻¹' closure {a.hom ⟨ζ, hζ⟩})
    (hζ'snd : pullback.snd f p ζ' = a.hom ⟨ζ, hζ⟩) :
    ∃ t : ↥(T₁ a : Scheme.{u}),
      ((T₁ a).ι ≫ pullback.fst (pullback.snd f p) a.hom) t = ζ' ∧ Ψ f L p a hd₃ t = ζ' := by
  obtain ⟨Ξ, hΞcl, hΞζ, -⟩ :=
    AlgebraicGeometry.exists_closure_eq_preimage_closure_and_ringKrullDim_stalk_eq_of_flat f
      (pullback.snd f p ≫ p) ζ
  have hΞM : Ξ ∈ Set.range (j f p a).base := by
    rw [range_j]
    change pullback.snd f _ Ξ ∈ a.domain
    rw [hΞζ]; exact hζ
  obtain ⟨ΞR, hΞR⟩ := hΞM
  have hsndR : pullback.snd (pullback.snd f p) a.hom ΞR = ⟨ζ, hζ⟩ := by
    apply a.domain.ι.injective
    rw [← Scheme.Hom.comp_apply, ← j_snd, Scheme.Hom.comp_apply, hΞR, hΞζ] ; rfl
  have h1 : pullback.fst (pullback.snd f p) a.hom ΞR ∈ closure ({ζ'} : Set ↥(pullback f p)) := by
    rw [hζ'cl, Set.mem_preimage, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
      hsndR]
    exact subset_closure rfl
  obtain ⟨θ, hθ₁, hθ₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd f p)
    (g := a.hom) ζ' ⟨ζ, hζ⟩ hζ'snd
  have hθcl : θ ∈ closure ({ΞR} : Set ↥(R a)) := by
    rw [(j f p a).isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton,
      Set.mem_preimage]
    rw [hΞR, hΞcl, Set.mem_preimage, ← Scheme.Hom.comp_apply, j_snd, Scheme.Hom.comp_apply, hθ₂]
    exact subset_closure rfl
  have hfst : pullback.fst (pullback.snd f p) a.hom ΞR = ζ' := by
    have h := (specializes_iff_mem_closure.mpr hθcl).map
      (pullback.fst (pullback.snd f p) a.hom).continuous
    rw [hθ₁] at h
    exact (h.antisymm (specializes_iff_mem_closure.mpr h1)).eq
  have hT : ΞR ∈ T₁ a := by
    change pullback.fst (pullback.snd f p) a.hom ΞR ∈ a.domain
    rw [hfst]; exact hζ'
  let t : ↥(T₁ a : Scheme.{u}) := ⟨ΞR, hT⟩
  have fixed : ω f L p a hd₃ t = ΞR := by
    apply (j f p a).injective
    rw [← Scheme.Hom.comp_apply, ω_j, Scheme.Hom.comp_apply]
    change ν f L p (j f p a ΞR) = j f p a ΞR
    rw [hΞR]
    exact fixed_generic f L p (Z := closure {w}) (by
      rw [hΞcl, hζcl, ← Set.preimage_comp]; rfl)
  exact ⟨t, hfst, by rw [← ω_fst, Scheme.Hom.comp_apply, fixed, hfst]⟩

end Generic

section Final

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
  (a : PartialAction k f p)

/-- A reversible step on a test scheme gives an identity step at a closed
point of any closed locus met by its source. -/
theorem rational_identity [IsAlgClosed k] (ha : a.Assoc L)
    {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    (γ : SchemeHomOver t f) (y : SchemeHomOver t p) (d : a.Defined γ y)
    (W : Set P) (closed : IsClosed W) (r : T) (hr : y.val r ∈ W)
    (rev : pair (L.inv t γ) (a.act γ y d) r ∈ a.domain) :
    ∃ x : SchemeHomOver (𝟙 (Spec (.of k))) p,
      x.val (fieldPoint k) ∈ W ∧ a.Defined (L.one _) x := by
  let U := pair (L.inv t γ) (a.act γ y d) ⁻¹ᵁ a.domain
  have : JacobsonSpace T := LocallyOfFiniteType.jacobsonSpace t
  obtain ⟨z, ⟨hz, hzW⟩, hzc⟩ := nonempty_inter_closedPoints
    (show ((U : Set T) ∩ y.val.base ⁻¹' W).Nonempty from ⟨r, rev, hr⟩)
    (U.isOpen.isLocallyClosed.inter (closed.preimage y.val.continuous).isLocallyClosed)
  obtain ⟨u, hu, uz⟩ :=
    Scheme.exists_SpecMap_comp_eq_of_isAlgClosed_of_isClosed_singleton t k z hzc
  have h : u ≫ t = 𝟙 _ := by
    rw [hu, Algebra.algebraMap_self]
    exact Spec.map_id _
  change u (fieldPoint k) = z at uz
  let g := GoodReductionJacobian.schemeHomOverComp u h γ
  let x := GoodReductionJacobian.schemeHomOverComp u h y
  have step : a.Defined g x := a.defined_comp u h γ y d
  have back : a.Defined (L.inv _ g) (a.act g x step) := by
    unfold Defined
    rw [a.act_comp u h γ y d, ← L.inv_natural _ _ u h γ, pair_precomp]
    rintro _ ⟨b, rfl⟩
    rw [Subsingleton.elim b (fieldPoint k), Scheme.Hom.comp_apply, uz]
    exact hz
  obtain ⟨identity, -⟩ := ha _ _ _ _ step back
  rw [L.inv_mul_cancel] at identity
  refine ⟨x, ?_, identity⟩
  change y.val (u (fieldPoint k)) ∈ W
  rw [uz]
  exact hzW

end Final

end SweptDivisor

end

end AbelianVarieties.NOSProofs.StableLocus

namespace GoodReductionJacobian.PartialAction

open AbelianVarieties.NOSProofs.StableLocus.SweptDivisor

theorem
    exists_stable_defined_one_of_closure_image_eq_closure_singleton
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (a : PartialAction k f p) (ha : a.Assoc L)
    (hcod : ∀ z : ↥(pullback f p),
      ringKrullDim ((pullback f p).presheaf.stalk z) ≤ 1 → z ∈ a.domain)
    (w w' : P) (hw₁ : ringKrullDim (P.presheaf.stalk w) = 1)
    (hw'₁ : ringKrullDim (P.presheaf.stalk w') = 1)
    (hsw : closure (a.hom.base '' ((a.domain.ι ≫ pullback.snd f p).base ⁻¹' closure {w})) =
      closure {w'}) :
    ∃ P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p,
      topologicalKrullDim ↥(closure {w'}) + 1 ≤ topologicalKrullDim ↥P ∧
      a.Stable (closure {w'}) ∧
      P₀.val (IsLocalRing.closedPoint k) ∈ closure {w'} ∧
      a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀ := by
  have : GeometricallyIrreducible f :=
    geometricallyIrreducible L
  obtain ⟨ζ, hζcl, hζw, hζdim⟩ :=
    AlgebraicGeometry.exists_closure_eq_preimage_closure_and_ringKrullDim_stalk_eq_of_flat f p w
  have hζ : ζ ∈ a.domain := hcod ζ (hζdim.trans hw₁).le
  have hw'eq : a.hom ⟨ζ, hζ⟩ = w' :=
    (inseparable_iff_closure_eq.mpr
      ((a.closure_image_preimage_closure_eq_closure_singleton {w} ζ hζ hζcl).symm.trans hsw)).eq
  obtain ⟨ζ', hζ'cl, hζ'w', hζ'dim⟩ :=
    AlgebraicGeometry.exists_closure_eq_preimage_closure_and_ringKrullDim_stalk_eq_of_flat f p w'
  have hζ' : ζ' ∈ a.domain := hcod ζ' (hζ'dim.trans hw'₁).le
  let y := a.act (δ₁ a) (x₁ a) (defined₁ a)
  obtain ⟨d, composed⟩ := ha _ _ _ _ (defined₁ a) (defined₂ a)
  obtain ⟨r, src, rev⟩ := generic_incidence f L p a d hζ hζcl hζ'
    (by rw [hw'eq]; exact hζ'cl) (by rw [hw'eq]; exact hζ'w')
  have atSrc : pair (γ₁ a) y r = ζ' := by rw [pair_γ₁_act₁]; exact src
  have atRev : pair (L.inv _ (γ₁ a)) (a.act (γ₁ a) y (defined₂ a)) r = ζ' := by
    rw [composed]
    exact rev
  have source : y.val r = w' := by
    rw [← hζ'w', ← atSrc, ← Scheme.Hom.comp_apply, pullback.lift_snd]
  have target : a.hom ⟨ζ', hζ'⟩ = w' := by
    have l : a.liftDom _ _ (defined₂ a) r = ⟨ζ', hζ'⟩ := by
      apply a.domain.ι.injective
      rw [← Scheme.Hom.comp_apply, liftDom_ι]
      exact atSrc
    rw [← l, ← Scheme.Hom.comp_apply, ← act_coe, ← hζ'w', ← atRev,
      ← Scheme.Hom.comp_apply, pullback.lift_snd]
  have hstab : a.Stable (closure {w'}) := by
    have h := a.closure_image_preimage_closure_eq_closure_singleton {w'} ζ' hζ' hζ'cl
    rw [target] at h
    intro z hz
    exact h.le (subset_closure ⟨z, hz, rfl⟩)
  obtain ⟨P₀, hP₀W, hP₀e⟩ := rational_identity f L p a ha (t₁ a) (γ₁ a) y (defined₂ a)
    (closure {w'}) isClosed_closure r (source.symm ▸ subset_closure rfl) (atRev.symm ▸ hζ')
  have dim := ringKrullDim_stalk_add_topologicalKrullDim_closure_of_isIntegral p w'
  rw [hw'₁, add_comm] at dim
  exact ⟨P₀, dim.le, hstab, hP₀W, hP₀e⟩

end GoodReductionJacobian.PartialAction
end

section
namespace GoodReductionJacobian.PartialAction


/-- Shrink a chart inside a dense open where the modification is
invertible. Factor through the open first, then through its inverse. -/
private theorem commonChart {G P X : Scheme.{u}} (π : X ⟶ P) (W : P.Opens)
    [IsIso (π ∣_ W)] (dense : Dense (W : Set P))
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (i : (V : Scheme.{u}) ⟶ P)
    [IsOpenImmersion i] :
    ∃ (U : G.Opens) (le : U ≤ V) (j : (U : Scheme.{u}) ⟶ X),
      Nonempty (U : Scheme.{u}) ∧ IsOpenImmersion j ∧
      j ≫ π = G.homOfLE le ≫ i ∧ Set.range (G.homOfLE le ≫ i).base ⊆ (W : Set P) := by
  let U := V.ι ''ᵁ (i ⁻¹ᵁ W)
  have le : U ≤ V := Scheme.Opens.ι_image_le _ _
  let g := G.homOfLE le ≫ i
  have inside : Set.range g ⊆ (W : Set P) := by
    rintro _ ⟨x, rfl⟩
    change G.homOfLE le x ∈ i ⁻¹ᵁ W
    apply (Scheme.Opens.mem_ι_image_iff V).mp
    exact (G.homOfLE_apply le x).symm ▸ x.property
  have ne : Nonempty (U : Scheme.{u}) := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := dense.inter_open_nonempty _ i.isOpenEmbedding.isOpen_range
      (Set.range_nonempty _)
    exact ⟨(V.ι.isoImage (i ⁻¹ᵁ W)).hom ⟨z, hz⟩⟩
  let l := IsOpenImmersion.lift W.ι g (by rw [Scheme.Opens.range_ι]; exact inside)
  have fac : l ≫ W.ι = g := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (l ≫ W.ι) := by rw [fac]; infer_instance
  have : IsOpenImmersion l := IsOpenImmersion.of_comp l W.ι
  refine ⟨U, le, l ≫ inv (π ∣_ W) ≫ (π ⁻¹ᵁ W).ι, ne, inferInstance, ?_, inside⟩
  rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  exact fac

/-- Lift a codimension-one point along a proper modification. -/
private theorem liftDivisor {k : Type u} [Field k] {P X : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) [IsProper p] [IsIntegral P] [IsIntegral X]
    (π : X ⟶ P) [IsProper π] (W : P.Opens) [IsIso (π ∣_ W)] (dense : Dense (W : Set P))
    (w : P) (dim : ringKrullDim (P.presheaf.stalk w) = 1)
    (normal : IsIntegrallyClosed (P.presheaf.stalk w)) :
    ∃ v : X, π.base v = w ∧ ringKrullDim (X.presheaf.stalk v) = 1 := by
  obtain ⟨v, hv, iso⟩ := exists_base_eq_isIso_stalkMap_of_isProper_of_ringKrullDim_stalk_eq_one
    p π W (dense.nonempty_iff.mpr ⟨w⟩) w dim normal
  refine ⟨v, hv, ?_⟩
  exact (ringKrullDim_eq_of_ringEquiv (asIso (π.stalkMap v)).commRingCatIsoToRingEquiv).symm.trans
    (show ringKrullDim (P.presheaf.stalk (π.base v)) = 1 by rw [hv, dim])

theorem
    exists_closure_image_eq_closure_singleton_of_ringKrullDim_eq_one
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (hn : ∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y))
    (D : P.Opens) (τ : (D : Scheme.{u}) ⟶ G) [IsProper τ] (hτ : τ ≫ f = D.ι ≫ p)
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u}))
    [IsOpenImmersion ι] (hτι : ι ≫ τ = V.ι)
    (w : P) (hw : w ∉ (D : Set P)) (hw₁ : ringKrullDim (P.presheaf.stalk w) = 1) :
    ∃ (P' : Scheme.{u}) (π : P' ⟶ P) (V' : G.Opens)
      (ι' : (V' : Scheme.{u}) ⟶ P') (hι' : ι' ≫ π ≫ p = V'.ι ≫ f) (a' : PartialAction k f (π ≫ p))
      (w' w'' : P'),
      IsIntegral P' ∧ (∀ y : P', IsIntegrallyClosed (P'.presheaf.stalk y)) ∧ IsProper π ∧
      topologicalKrullDim ↥P' = topologicalKrullDim ↥G ∧
      Nonempty (V' : Scheme.{u}) ∧ IsOpenImmersion ι' ∧
      a'.Compatible L V' ι' hι' ∧ a'.Maximal ∧
      (∀ z : ↥(pullback f (π ≫ p)),
        ringKrullDim ((pullback f (π ≫ p)).presheaf.stalk z) ≤ 1 → z ∈ a'.domain) ∧
      π.base w' = w ∧
      ringKrullDim (P'.presheaf.stalk w') = 1 ∧ ringKrullDim (P'.presheaf.stalk w'') = 1 ∧
      closure (a'.hom.base '' ((a'.domain.ι ≫ pullback.snd f (π ≫ p)).base ⁻¹' closure {w'})) =
        closure {w''} := by
  have hι₀ : (ι ≫ D.ι) ≫ p = V.ι ≫ f := by rw [Category.assoc, ← hτ, ← Category.assoc, hτι]
  have : IsOpenImmersion (ι ≫ D.ι) := inferInstance
  obtain ⟨a, hc, -, hcod⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_partialAction_compatible_maximal_of_isProper k f
      L p hn V (ι ≫ D.ι) hι₀
  have : GeometricallyIrreducible f := geometricallyIrreducible L
  have : LocallyOfFiniteType f := inferInstance
  obtain ⟨ζ, hζcl, hζw, hζdim⟩ :=
    AlgebraicGeometry.exists_closure_eq_preimage_closure_and_ringKrullDim_stalk_eq_of_flat f p w
  have hζ₁ : ringKrullDim ((pullback f p).presheaf.stalk ζ) = 1 := by rw [hζdim, hw₁]
  have hζdom : ζ ∈ a.domain := hcod ζ (by rw [hζ₁])
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsReduced (pullback f p) :=
    isReduced_of_smooth_of_isReduced (pullback.snd f p)
  have : IsIntegral (pullback f p) := isIntegral_of_irreducibleSpace_of_isReduced _
  have : AlgebraicGeometry.IsNormal P := ⟨fun _ => inferInstance, hn⟩
  have hζn := (AlgebraicGeometry.isNormal_of_smooth (pullback.snd f p)).stalk_normal ζ
  have : Nonempty ↥(a.domain : Scheme.{u}) := ⟨⟨ζ, hζdom⟩⟩
  have : IsIntegral (a.domain : Scheme.{u}) := inferInstance
  -- The image contains the original chart by compatibility with the identity.
  have hdomα : DenseRange a.hom.base := by
    let v : SchemeHomOver (V.ι ≫ f) (V.ι ≫ f) := ⟨𝟙 _, Category.id_comp _⟩
    obtain ⟨d, hd⟩ := hc _ (L.one _) v v (L.one_mul _ _).symm
    have factor : a.liftDom _ _ d ≫ a.hom = ι ≫ D.ι := by
      simpa only [act_coe, modelPoint_coe, v, Category.id_comp] using congrArg Subtype.val hd
    have dense : DenseRange (a.liftDom _ _ d ≫ a.hom).base := by
      rw [factor]
      exact (ι ≫ D.ι).isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _
    exact DenseRange.of_comp (g := (a.liftDom _ _ d).base) dense
  have hbd : a.hom.base ⟨ζ, hζdom⟩ ∉ (D : Set P) :=
    GoodReductionJacobian.PartialAction.hom_base_notMem_of_snd_notMem_of_isProper k f L p D τ hτ V
      ι hτι a hc ⟨ζ, hζdom⟩ (by
      change (pullback.snd f p).base ζ ∉ (D : Set P); rw [hζw]; exact hw)
  have hnd : ringKrullDim (P.presheaf.stalk (a.hom.base ⟨ζ, hζdom⟩)) ≠ 0 := by
    intro h0
    have eq := (ringKrullDim_stalk_eq_zero_iff_mem_genericPoints P _).mp h0
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at eq
    apply hbd
    rw [eq]
    obtain ⟨v⟩ := (inferInstance : Nonempty (V : Scheme.{u}))
    exact ((genericPoint_spec P).mem_open_set_iff D.isOpen).mpr
      ⟨_, Set.mem_univ _, (ι v).property⟩
  obtain ⟨P'', p'', hP''i, hP''p, β, hβ, W, hWd, hβW, U', hU', hζU', α', hα', hα'ζ⟩ :=
    exists_isProper_isIso_morphismRestrict_ringKrullDim_stalk_eq_one_of_ringKrullDim_stalk_eq_one
      (pullback.fst f p ≫ f) p a.domain a.hom (by rw [a.hom_comp, pullback.condition]) hdomα ζ hζdom
        hζ₁ hζn hnd
  have : IsProper (β ≫ p) := hβ.symm ▸ hP''p
  have : IsProper β := IsProper.of_comp β p
  obtain ⟨P', ν, hP'i, hP'n, finite, -, hνdim, iso⟩ :=
    exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral k p''
  let π := ν ≫ β
  have : IsIso (π ∣_ W) := by
    have hνW : IsIso (ν ∣_ (β ⁻¹ᵁ W)) := by
      apply iso
      intro v hv
      have := hn (β v)
      have := isIso_stalkMap_of_isIso_morphismRestrict β W v hv
      exact IsIntegrallyClosed.of_equiv (asIso (β.stalkMap v)).commRingCatIsoToRingEquiv
    unfold π
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hνW hβW
  obtain ⟨w', hπw', hw'₁⟩ := liftDivisor p π W hWd w hw₁ (hn w)
  let ι₀ := ι ≫ D.ι
  obtain ⟨V', hV'V, ι', ne, openChart, hι'ι₀, hV'W⟩ := commonChart π W hWd V ι₀
  have hι' : ι' ≫ π ≫ p = V'.ι ≫ f := by
    rw [← Category.assoc, hι'ι₀]
    unfold ι₀
    rw [Category.assoc, hι₀, ← Category.assoc, Scheme.homOfLE_ι]
  obtain ⟨a', hc', hm', hcod'⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_partialAction_compatible_maximal_of_isProper
      k f L (π ≫ p) hP'n V' ι' hι'
  refine ⟨P', π, ?_⟩
  obtain ⟨ζ', hζ'cl, hζ'w, hζ'dim⟩ :=
    AlgebraicGeometry.exists_closure_eq_preimage_closure_and_ringKrullDim_stalk_eq_of_flat f ((ν ≫
      β) ≫ p) w'
  have hζ'dom : ζ' ∈ a'.domain := hcod' ζ' (by rw [hζ'dim, hw'₁])
  let w'' : P' := a'.hom.base ⟨ζ', hζ'dom⟩
  have : IsLocallyNoetherian P' := LocallyOfFiniteType.isLocallyNoetherian ((ν ≫ β) ≫ p)
  have hνw'' : ν.base w'' = α'.base ⟨ζ, hζU'⟩ :=
    GoodReductionJacobian.PartialAction.compare_model_actions k f L p V ι₀
      hι₀ a hc w ζ
      hζcl p'' β hβ W U' hU' hζU' α' hα' ν V' hV'V hV'W ι' hι'ι₀ hι' a' hc' w' hπw' ζ'
        hζ'dom hζ'cl
  have hw''₁ : ringKrullDim (P'.presheaf.stalk w'') = 1 := by rw [hνdim, hνw'', hα'ζ]
  have hsweep := a'.closure_image_preimage_closure_eq_closure_singleton {w'} ζ' hζ'dom hζ'cl
  -- The common chart alone determines the dimension, independently of the modification.
  have hdimP' : topologicalKrullDim ↥P' = topologicalKrullDim ↥G := by
    have : IsIntegral G := AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace f
    exact (AlgebraicGeometry.topologicalKrullDim_eq_of_iso_opens f ((ν ≫ β) ≫ p)
      V' ι'.opensRange ((Scheme.Opens.nonempty_iff _).mp inferInstance) ι'.isoOpensRange).symm
  exact ⟨V', ι', hι', a', w', w'', hP'i, hP'n, inferInstance, hdimP', inferInstance,
    inferInstance, hc', hm', hcod',
    hπw', hw'₁, hw''₁, hsweep⟩

end GoodReductionJacobian.PartialAction
end

namespace GoodReductionJacobian.PartialAction

theorem
    exists_compatible_stable_defined_one_of_not_isProper
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f] (hG : ¬ IsProper f) :
    ∃ (V : G.Opens) (_ : Nonempty (V : Scheme.{u})) (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of
      k))
      (_ : IsSeparated p) (_ : LocallyOfFiniteType p) (_ : IsIntegral P)
      (ι : (V : Scheme.{u}) ⟶ P) (_ : IsOpenImmersion ι) (hι : ι ≫ p = V.ι ≫ f)
      (a : PartialAction k f p), a.Compatible L V ι hι ∧ a.UnitActs L ∧ a.Assoc L ∧
      ∃ (W : Set ↥P), IsClosed W ∧ a.Stable W ∧ topologicalKrullDim ↥W + 1 ≤ (g : WithBot ℕ∞) ∧
        ∃ P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p,
          P₀.val (IsLocalRing.closedPoint k) ∈ W ∧ a.Defined (L.one (𝟙 (Spec (CommRingCat.of k))))
            P₀ := by
  have : Smooth f := SmoothOfRelativeDimension.smooth g f
  have : IsIntegral G := isIntegral_of_smooth_of_preconnectedSpace f
  have : IsIntegrallyClosed Γ(Spec (.of k), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  obtain ⟨X, r, U, u, V, j, hr, hX, normal, hu, overBase, hV, hj, sectionV⟩ :=
    exists_isProper_isIntegrallyClosed_stalk_isOpenImmersion_comp_eq_of_isSeparated
      k f (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk f x).2)
  obtain ⟨Y, π, A, i, hY, normalY, hπ, hA, hi, sectionA, y, out, height⟩ :=
    exists_isProper_notMem_ringKrullDim_stalk_eq_one_of_not_isProper
      k f hG r normal U u overBase V j sectionV
  -- The exceptional point determines the orbit closure on the modified model.
  have comm : ((π ∣_ U) ≫ u) ≫ f = (π ⁻¹ᵁ U).ι ≫ π ≫ r := by
    rw [Category.assoc, overBase, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  obtain ⟨P, q, B, b, hb, a, x, z, hP, _, hq, dim, hB, openB, compat, maximal,
      regular, _, dx, dz, swept⟩ :=
    exists_closure_image_eq_closure_singleton_of_ringKrullDim_eq_one k f L (π ≫ r)
      normalY (π ⁻¹ᵁ U) ((π ∣_ U) ≫ u) comm A i sectionA y out height
  let p := q ≫ π ≫ r
  have : IsProper p := by unfold p; infer_instance
  obtain ⟨unit, assoc⟩ :=
    unitActs_and_assoc_of_compatible_of_maximal k f L p B b hb a compat maximal
  refine ⟨B, hB, P, p, inferInstance, inferInstance, hP, b, openB, hb, a, compat,
    unit, assoc, closure {z}, isClosed_closure, ?_⟩
  obtain ⟨point, bound, stable, mem, defined⟩ :=
    exists_stable_defined_one_of_closure_image_eq_closure_singleton
      k f L p a assoc regular x z dx dz swept
  exact ⟨stable, bound.trans (dim.le.trans (SmoothOfRelativeDimension.topologicalKrullDim_le f g)),
    point, mem, defined⟩

end GoodReductionJacobian.PartialAction
