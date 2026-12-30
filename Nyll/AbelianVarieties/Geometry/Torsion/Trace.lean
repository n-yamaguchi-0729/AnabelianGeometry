/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.EndDegree
public import Nyll.AbelianVarieties.Geometry.GroupLaw
public import Nyll.AbelianVarieties.Geometry.Quotients.Descent
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
public import Nyll.SchemeTheory.Etale.Neighborhoods
public import Nyll.SchemeTheory.Descent.GaloisClosedSubschemes
public import Nyll.AbelianVarieties.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.MultiplicationBaseChange
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.GeometricallyConnectedIdentityComponent
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawCompMulEqMulComp
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawSmoothOfRelativeDimension
public import Nyll.AlgebraicCurves.Geometry.Picard.CompEqOpenImmersion
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import Nyll.SchemeTheory.Gluing.OpenSubschemes
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Galois traces and retractions onto proper subgroups

Descend the finite Galois trace of a torsor and use it to construct a retraction
onto a proper commutative subgroup, up to multiplication by a positive integer.
-/

@[expose] public section

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.FiniteGaloisDescent.GaloisDescent

universe u

/-- Multiply the translation coordinates of the universal point in the conjugate frames.
The Galois action permutes the factors, so their product descends. -/
theorem exists_schemeHomOverComp_act_eq_mul_nsmul_finrank_of_isGalois
    (K : Type u) [Field K] {A : Scheme.{u}} (fA : A ⟶ Spec (CommRingCat.of K))
    [IsSeparated fA] [LocallyOfFiniteType fA]
    (LA : RelativeGroupLaw K fA) (hc : LA.IsCommutative)
    {V : Scheme.{u}} (g : V ⟶ Spec (CommRingCat.of K))
    (act : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)),
      SchemeHomOver t fA → SchemeHomOver t g → SchemeHomOver t g)
    (act_natural : ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
      (t' : T' ⟶ Spec (CommRingCat.of K)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
      (a : SchemeHomOver t fA) (v : SchemeHomOver t g),
      GoodReductionJacobian.schemeHomOverComp ψ hψ (act t a v) =
        act t' (GoodReductionJacobian.schemeHomOverComp ψ hψ a)
          (GoodReductionJacobian.schemeHomOverComp ψ hψ v))
    (act_mul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
      (a b : SchemeHomOver t fA) (v : SchemeHomOver t g),
      act t (LA.mul t a b) v = act t a (act t b v))
    (act_torsor : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (v w : SchemeHomOver t g),
      ∃! a : SchemeHomOver t fA, act t a v = w)
    (K' : Type u) [Field K'] [Algebra K K'] [FiniteDimensional K K'] [IsGalois K K']
    (P : Spec (CommRingCat.of K') ⟶ V) (hP : P ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K
      K'))) :
    ∃ φ : SchemeHomOver g fA,
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (a : SchemeHomOver t fA)
        (v : SchemeHomOver t g),
        NeronModelInfra.schemeHomOverComp (act t a v) φ =
          LA.mul t (NeronModelInfra.schemeHomOverComp v φ) (LA.nsmul t
            (Module.finrank K K') a) := by
  classical
  let b := Stacks.Descent.specOfExtension K K'
  let p := pullback.fst g b
  let q := pullback.snd g b
  let r := q ≫ b
  let universal : SchemeHomOver r g := ⟨p, pullback.condition⟩
  let twist (σ : K' ≃ₐ[K] K') := Spec.map (CommRingCat.ofHom (σ : K' →+* K'))
  let frame (σ : K' ≃ₐ[K] K') : SchemeHomOver r g :=
    ⟨q ≫ twist σ ≫ P, by
      rw [Category.assoc, Category.assoc, hP]
      exact congrArg (q ≫ ·) (AlgebraicGeometry.specMapAlgAut_comp_structureMap K K' σ)⟩
  let coord (σ : K' ≃ₐ[K] K') := (act_torsor r (frame σ) universal).choose
  have spec (σ : K' ≃ₐ[K] K') : act r (coord σ) (frame σ) = universal :=
    (act_torsor r (frame σ) universal).choose_spec.1
  let : CommGroup (SchemeHomOver r fA) := LA.pointCommGroup hc r
  let norm : SchemeHomOver r fA := ∏ σ, coord σ
  let F := pullback.lift norm.val q (show norm.val ≫ fA = q ≫ b from norm.property)
  have invariant (τ : K' ≃ₐ[K] K') : galTwist g τ ≫ norm.val = norm.val := by
    let u := galTwist g τ
    have hu : u ≫ r = r := by
      unfold r q b u
      rw [← Category.assoc, galTwist_snd, Category.assoc]
      exact congrArg (q ≫ ·) (AlgebraicGeometry.specMapAlgAut_comp_structureMap K K' τ)
    let R := LA.restrictionHom r r u hu
    suffices R norm = norm from congrArg Subtype.val this
    unfold norm
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ =>
      (act_torsor r (frame (τ * σ)) universal).unique ?_ (spec _)
    have shift : GoodReductionJacobian.schemeHomOverComp u hu (frame σ) = frame (τ * σ) := by
      apply Subtype.ext
      change u ≫ q ≫ twist σ ≫ P = q ≫ twist (τ * σ) ≫ P
      have mul : twist (τ * σ) = twist τ ≫ twist σ := by
        unfold twist
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rfl
      rw [← Category.assoc, show u ≫ q = q ≫ twist τ from galTwist_snd g τ,
        Category.assoc, mul, Category.assoc]
    change act r (GoodReductionJacobian.schemeHomOverComp u hu (coord σ)) (frame (τ * σ)) = _
    rw [← shift, ← act_natural, spec]
    exact Subtype.ext (galTwist_fst g τ)
  have descent (τ : K' ≃ₐ[K] K') : galTwist g τ ≫ F = F ≫ galTwist fA τ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, galTwist_fst, pullback.lift_fst]
      exact invariant τ
    · rw [Category.assoc, Category.assoc, galTwist_snd, pullback.lift_snd,
        ← Category.assoc, pullback.lift_snd]
      exact galTwist_snd g τ
  obtain ⟨φ, hover, fac⟩ := exists_eq_pullback_map g fA F (pullback.lift_snd _ _ _) descent
  have eval : norm.val = p ≫ φ := by
    have h := congrArg (· ≫ pullback.fst fA b) fac
    unfold F pullback.map at h
    erw [pullback.lift_fst, pullback.lift_fst] at h
    exact h
  let m : SchemeHomOver g fA := ⟨φ, hover⟩
  refine ⟨m, fun {T} t a v => ?_⟩
  let l := pullback.fst t b
  let k := pullback.snd t b
  let s := k ≫ b
  have hl : l ≫ t = s := pullback.condition
  let : CommGroup (SchemeHomOver s fA) := LA.pointCommGroup hc s
  let R := LA.restrictionHom t s l hl
  let graph (x : SchemeHomOver t g) := pullback.lift (l ≫ x.val) k
    (show (l ≫ x.val) ≫ g = k ≫ b by rw [Category.assoc, x.property]; exact hl)
  have base (x : SchemeHomOver t g) : graph x ≫ r = s := by
    unfold r q graph
    rw [← Category.assoc, pullback.lift_snd]
  let C (x : SchemeHomOver t g) := LA.restrictionHom r s (graph x) (base x)
  have product (x : SchemeHomOver t g) :
      R (NeronModelInfra.schemeHomOverComp x m) = ∏ σ, C x (coord σ) := by
    rw [← map_prod (C x) coord Finset.univ]
    apply Subtype.ext
    change l ≫ x.val ≫ φ = graph x ≫ norm.val
    rw [eval, ← Category.assoc (graph x), pullback.lift_fst, Category.assoc]
  let origin (σ : K' ≃ₐ[K] K') : SchemeHomOver s g :=
    ⟨k ≫ twist σ ≫ P, by
      rw [Category.assoc, Category.assoc, hP]
      exact congrArg (k ≫ ·) (AlgebraicGeometry.specMapAlgAut_comp_structureMap K K' σ)⟩
  have translates (x : SchemeHomOver t g) (σ : K' ≃ₐ[K] K') :
      act s (C x (coord σ)) (origin σ) = GoodReductionJacobian.schemeHomOverComp l hl x := by
    have h := act_natural r s (graph x) (base x) (coord σ) (frame σ)
    have he : GoodReductionJacobian.schemeHomOverComp (graph x) (base x) (frame σ) = origin σ := by
      apply Subtype.ext
      change graph x ≫ q ≫ twist σ ≫ P = k ≫ twist σ ≫ P
      rw [← Category.assoc, pullback.lift_snd]
    rw [spec, he] at h
    exact h.symm.trans (Subtype.ext (pullback.lift_fst _ _ _))
  have each (σ : K' ≃ₐ[K] K') : C (act t a v) (coord σ) = R a * C v (coord σ) := by
    apply (act_torsor s (origin σ) (GoodReductionJacobian.schemeHomOverComp l hl
      (act t a v))).unique
    · exact translates _ _
    · change act s (LA.mul s (R a) (C v (coord σ))) _ = _
      rw [act_mul, translates, act_natural] ; rfl
  have card : Fintype.card (K' ≃ₐ[K] K') = Module.finrank K K' := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank K K'
  apply Subtype.ext
  apply (cancel_epi l).mp
  suffices R (NeronModelInfra.schemeHomOverComp (act t a v) m) =
      R (LA.mul t (NeronModelInfra.schemeHomOverComp v m) (LA.nsmul t (Module.finrank K K') a)) from
    congrArg Subtype.val this
  rw [product]
  simp only [each]
  rw [Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, card, _root_.mul_comm, ← product v]
  change _ = GoodReductionJacobian.schemeHomOverComp l hl _
  rw [LA.mul_natural, LA.nsmul_natural]
  exact congrArg (LA.mul s (R (NeronModelInfra.schemeHomOverComp v m)))
    (LA.pointGroup_pow_eq_nsmul s (R a) _)

end GoodReductionJacobian.RelativeGroupLaw

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
universe u

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

/-- A test point of a fibre is an ordinary point with prescribed quotient. -/
private noncomputable def fibreCoordinates {k K : Type u} [Field k] [Field K] {G Q : Scheme.{u}}
    {f : G ⟶ Spec (.of k)} {p : Q ⟶ Spec (.of k)}
    (q : SchemeHomOver f p) (u : Spec (.of K) ⟶ Q) {T : Scheme.{u}} (t : T ⟶ Spec (.of K)) :
    SchemeHomOver t (pullback.snd q.val u) ≃
      {x : SchemeHomOver (t ≫ u ≫ p) f // (x ⊚ q).val = t ≫ u} where
  toFun v := by
    have h : (v.val ≫ pullback.fst q.val u) ≫ q.val = t ≫ u := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, v.property]
    exact ⟨⟨v.val ≫ pullback.fst q.val u, by
      refine (congrArg ((v.val ≫ pullback.fst q.val u) ≫ ·) q.property.symm).trans ?_
      rw [← Category.assoc, h, Category.assoc]⟩, h⟩
  invFun x := ⟨pullback.lift x.val.val t x.property, pullback.lift_snd _ _ _⟩
  left_inv v := Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans v.property.symm))
  right_inv x := Subtype.ext (Subtype.ext (pullback.lift_fst _ _ _))

/-- A separable point of a smooth fibre gives a splitting point over its normal closure. -/
private theorem splittingPoint {K : Type u} [Field K] {V : Scheme.{u}}
    (p : V ⟶ Spec (.of K)) [Smooth p] [Nonempty V] :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E) (_ : IsGalois K E),
      Nonempty (SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K E))) p) := by
  obtain ⟨F, _, _, _, _, x, hx⟩ :=
    exists_isSeparable_specMap_comp_eq_of_smooth_of_nonempty K p
  let i : F →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let : Algebra F (SeparableClosure K) := i.toRingHom.toAlgebra
  have : IsScalarTower K F (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  let E := IntermediateField.normalClosure K F (SeparableClosure K)
  have fin : FiniteDimensional K E := normalClosure.is_finiteDimensional K F (SeparableClosure K)
  have gal : IsGalois K E := IsGalois.normalClosure_of_isSeparable K F (SeparableClosure K)
  let e : F →ₐ[K] E := (normalClosure.algHomEquiv K F (SeparableClosure K)).symm i
  let r := Spec.map (CommRingCat.ofHom e.toRingHom)
  refine ⟨E, inferInstance, inferInstance, fin, gal, ⟨r ≫ x, ?_⟩⟩
  have comp : algebraMap K E = e.toRingHom.comp (algebraMap K F) := e.comp_algebraMap.symm
  rw [Category.assoc, hx, comp, CommRingCat.ofHom_comp, Spec.map_comp]

private theorem cancel_point_translation {k : Type u} [Field k] {G T : Scheme.{u}}
    {f : G ⟶ Spec (.of k)} (L : RelativeGroupLaw k f) {t : T ⟶ Spec (.of k)}
    {x y a : SchemeHomOver t f} (h : L.mul t x a = L.mul t y a) : x = y := by
  have h' := congrArg (fun z => L.mul t z (L.inv t a)) h
  rw [L.mul_assoc, L.mul_assoc, L.mul_inv_cancel, L.mul_one, L.mul_one] at h'
  exact h'

/-- Extend a point of the abelian scheme from the generic residue field.
The value of the extension is prescribed before descending to the fibre. -/
private theorem extendAtGeneric {k : Type u} [Field k] {G A : Scheme.{u}} [IsIntegral G]
    (f : G ⟶ Spec (.of k)) [Smooth f] [IsSeparated f] [QuasiCompact f]
    {p : A ⟶ Spec (.of k)} (abelian : AbelianSchemePropertyBundle k p)
    (x : Spec (G.residueField (genericPoint G)) ⟶ A)
    (hx : x ≫ p = G.fromSpecResidueField (genericPoint G) ≫ f) :
    ∃ ψ : SchemeHomOver f p, G.fromSpecResidueField (genericPoint G) ≫ ψ.val = x := by
  let η := genericPoint G
  have : Smooth p := abelian.smooth
  have : IsIso (G.residue η) := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(show G.functionField →+* G.residueField η from (G.residue η).hom).injective,
      G.residue_surjective η⟩
  let e := asIso (Spec.map (G.residue η))
  have compat : (e.inv ≫ x) ≫ p = G.fromSpecStalk η ≫ f := by
    rw [Category.assoc, hx, Iso.inv_comp_eq]
    exact Category.assoc _ _ _
  obtain ⟨U, mem, a, hover, germ⟩ :=
    Scheme.exists_opens_extension_of_fromSpecStalk f p η _ compat
  have : Nonempty U.toScheme := ⟨⟨η, mem⟩⟩
  obtain ⟨ψ, base, agrees⟩ := exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle
    f abelian U.ι a hover
  refine ⟨⟨ψ, base⟩, ?_⟩
  change (e.hom ≫ G.fromSpecStalk η) ≫ ψ = x
  rw [Category.assoc, ← Scheme.Opens.fromSpecStalkOfMem_ι U η mem, Category.assoc,
    agrees, germ, Iso.hom_inv_id_assoc]

private theorem forget_translation {k K : Type u} [Field k] [Field K]
    {A T : Scheme.{u}} {f : A ⟶ Spec (.of k)} (L : RelativeGroupLaw k f)
    (b : Spec (.of K) ⟶ Spec (.of k)) (t : T ⟶ Spec (.of K)) (n : ℕ)
    (a : SchemeHomOver (t ≫ b) f) (x y : SchemeHomOver t (baseChangeStr b f))
    (h : y = (L.baseChange b).mul t x
      ((L.baseChange b).nsmul t n (baseChangePointOfBase b a))) :
    baseChangePointToBase b y = L.mul _ (baseChangePointToBase b x) (L.nsmul _ n a) := by
  rw [h, baseChangePointToBase_mul, baseChangePointToBase_nsmul, baseChangePointToBase_ofBase]

private theorem normalized_translation {k : Type u} [Field k] {G A T : Scheme.{u}}
    {f : G ⟶ Spec (.of k)} {p : A ⟶ Spec (.of k)} (L : RelativeGroupLaw k f)
    (LA : RelativeGroupLaw k p) (hc : LA.IsCommutative) {t : T ⟶ Spec (.of k)}
    (u x : SchemeHomOver t f) (ψ π : SchemeHomOver f p) (r a : SchemeHomOver t p)
    (hom : L.mul t u x ⊚ π = LA.mul t (u ⊚ π) (x ⊚ π))
    (evaluate : ∀ z : SchemeHomOver t f, z ⊚ π = LA.mul t (z ⊚ ψ) r)
    (shift : L.mul t u x ⊚ ψ = LA.mul t (x ⊚ ψ) a) :
    u ⊚ π = a := by
  rw [evaluate, shift, evaluate x, hc t (x ⊚ ψ) a, LA.mul_assoc] at hom
  exact cancel_point_translation LA hom.symm

/-- Split a subgroup inclusion after multiplication by the degree of a splitting field. -/
theorem exists_retraction_up_to_nsmul_of_proper_subgroup
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [Smooth f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    {A : Scheme.{u}} (j : A ⟶ G) [IsClosedImmersion j] [ConnectedSpace A] [IsProper (j ≫ f)]
    [Smooth (j ≫ f)] (LA : RelativeGroupLaw k (j ≫ f))
    (hj : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (j ≫ f)),
      NeronModelInfra.schemeHomOverComp (LA.mul t x y) (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f))) :
    ∃ (n : ℕ) (π : SchemeHomOver f (j ≫ f)), 0 < n ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp (L.mul t x y) π =
          LA.mul t (NeronModelInfra.schemeHomOverComp x π)
            (NeronModelInfra.schemeHomOverComp y π)) ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t (j ≫ f)),
        NeronModelInfra.schemeHomOverComp
            (NeronModelInfra.schemeHomOverComp x (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f)) π =
          LA.nsmul t n x := by
  classical
  let jG : SchemeHomOver (j ≫ f) f := ⟨j, rfl⟩
  have mono {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} :
      Function.Injective (fun x : SchemeHomOver t (j ≫ f) => x ⊚ jG) := by
    intro x y h
    exact Subtype.ext ((cancel_mono j).mp (congrArg Subtype.val h))
  have hAc : LA.IsCommutative := by
    intro T t x y
    apply mono
    exact (hj t x y).trans ((hc t _ _).trans (hj t y x).symm)
  obtain ⟨a, ha⟩ := exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing LA
  obtain ⟨g, hg⟩ := exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing L
  have normal {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) (x : SchemeHomOver t f)
      (z : SchemeHomOver t (j ≫ f)) :
      ∃ z' : SchemeHomOver t (j ≫ f),
        z' ⊚ jG = L.mul t (L.mul t x (z ⊚ jG)) (L.inv t x) := by
    refine ⟨z, ?_⟩
    rw [hc t x, L.mul_assoc, L.mul_inv_cancel, L.mul_one]
  obtain ⟨Q,fQ,LQ,q,_,_,_,_,smoothQ,_,hom,_,hqker⟩ :=
    exists_quotient_smoothOfRelativeDimension_sub_of_isClosedImmersion_of_isAlgClosed
      k f L g j LA a hj normal
  have hqH : IsHom L LQ q := hom
  have : Smooth q.val := SmoothOfRelativeDimension.smooth a _
  have : IsIntegral G := isIntegral_of_smooth_of_preconnectedSpace f
  let η := genericPoint G
  let y := q.val η
  let K := Q.residueField y
  let ιη := Q.fromSpecResidueField y
  let b := ιη ≫ fQ
  let V := q.val.fiber y
  let gV := q.val.fiberToSpecResidueField y
  let ιV := q.val.fiberι y
  have hSmoothV : Smooth gV := inferInstanceAs (Smooth (pullback.snd q.val ιη))
  have : Nonempty V := ⟨q.val.asFiber η⟩
  have sep : IsSeparated (baseChangeStr b (j ≫ f)) :=
    inferInstanceAs (IsSeparated (pullback.snd (j ≫ f) b))
  have lft : LocallyOfFiniteType (baseChangeStr b (j ≫ f)) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd (j ≫ f) b))
  let coord {T : Scheme.{u}} {t : T ⟶ Spec (.of K)} (x : SchemeHomOver t gV) :=
    (fibreCoordinates q ιη t x).val
  have ext {T : Scheme.{u}} {t : T ⟶ Spec (.of K)} {x y : SchemeHomOver t gV}
      (h : coord x = coord y) : x = y :=
    (fibreCoordinates q ιη t).injective (Subtype.ext h)
  let translate {T : Scheme.{u}} (t : T ⟶ Spec (.of K))
      (a : SchemeHomOver t (baseChangeStr b (j ≫ f))) (x : SchemeHomOver t gV) :=
    (fibreCoordinates q ιη t).symm
      ⟨L.mul _ (baseChangePointToBase b a ⊚ jG) (coord x), by
        erw [hqH.mul, (hqker _ _).mpr ⟨_, rfl⟩, LQ.one_mul]
        exact (fibreCoordinates q ιη t x).property⟩
  have shift {T : Scheme.{u}} (t : T ⟶ Spec (.of K))
      (a : SchemeHomOver t (baseChangeStr b (j ≫ f))) (x : SchemeHomOver t gV) :
      coord (translate t a x) = L.mul _ (baseChangePointToBase b a ⊚ jG) (coord x) :=
    Subtype.ext (pullback.lift_fst _ _ _)
  have move {T : Scheme.{u}} (t : T ⟶ Spec (.of K)) (x y : SchemeHomOver t gV) :
      ∃! a, translate t a x = y := by
    have eq : coord y ⊚ q = coord x ⊚ q :=
      Subtype.ext ((fibreCoordinates q ιη t y).property.trans
        (fibreCoordinates q ιη t x).property.symm)
    have ker : L.mul _ (coord y) (L.inv _ (coord x)) ⊚ q = LQ.one _ := by
      rw [hqH.mul, hqH.inv, eq, LQ.mul_inv_cancel]
    obtain ⟨w, hw⟩ := (hqker _ _).mp ker
    have hit : translate t (baseChangePointOfBase b w) x = y := by
      apply ext
      erw [shift, baseChangePointToBase_ofBase, hw, L.mul_assoc, L.inv_mul_cancel, L.mul_one]
    refine ⟨_, hit, fun a ha => (baseChangePointEquiv b t).injective (mono ?_)⟩
    have h := congrArg coord (ha.trans hit.symm)
    erw [shift, shift] at h
    exact cancel_point_translation L h
  obtain ⟨E, _, _, _, _, ⟨P⟩⟩ := @splittingPoint K _ V gV hSmoothV _
  obtain ⟨φ, hφ⟩ :=
    @exists_schemeHomOverComp_act_eq_mul_nsmul_finrank_of_isGalois K _ _
      (baseChangeStr b (j ≫ f)) sep lft (LA.baseChange b) (hAc.baseChange b) V gV translate (by
        intro T T' t t' u hu a x
        have nat (v : SchemeHomOver t gV) :
            coord (GoodReductionJacobian.schemeHomOverComp u hu v) =
              GoodReductionJacobian.schemeHomOverComp u (show u ≫ t ≫ b = t' ≫ b by
                rw [← Category.assoc, hu]) (coord v) := Subtype.ext (Category.assoc _ _ _)
        apply ext
        erw [nat, shift, shift, L.mul_natural, nat, baseChangePointToBase_schemeHomOverComp]
        exact congrArg
          (fun z => L.mul _ z (coord (GoodReductionJacobian.schemeHomOverComp u hu x)))
          (Subtype.ext (Category.assoc _ _ _).symm))
      (by
        intro T t a c x
        apply ext
        erw [shift, shift, shift, baseChangePointToBase_mul, hj, L.mul_assoc])
      move E _ _ _ _ P.val P.property
  let nn := Module.finrank K E
  let φA := baseChangePointToBase b φ
  have hover : ιV ≫ f = gV ≫ b := by
    change pullback.fst q.val ιη ≫ f = _
    exact (congrArg (pullback.fst q.val ιη ≫ ·) q.property.symm).trans
      (pullback.condition_assoc fQ)
  have family : SmoothProperConnectedFamily (j ≫ f) := by
    refine ⟨inferInstance, inferInstance, fun s => ?_⟩
    have all : (j ≫ f) ⁻¹' {s} = Set.univ :=
      Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
    rw [all]
    exact isConnected_univ
  have hAab := family.withLaw LA
  let ξ := q.val.asFiberHom η
  have point : (ξ ≫ φA.val) ≫ j ≫ f = G.fromSpecResidueField η ≫ f := by
    rw [Category.assoc, φA.property]
    exact (congrArg (ξ ≫ ·) hover.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (q.val.asFiberHom_fiberι η)))
  obtain ⟨ψpt, value⟩ := extendAtGeneric f hAab _ point
  have hVψ : φA.val = ιV ≫ ψpt.val := by
    have : IsReduced V := AlgebraicGeometry.isReduced_of_smooth_of_isAffine gV
    have : IsDominant ξ := by
      constructor
      intro z
      rw [Scheme.Hom.range_asFiberHom, ιV.isEmbedding.isInducing.closure_eq_preimage_closure_image,
        Set.image_singleton, Set.mem_preimage, q.val.fiberι_asFiber]
      exact (genericPoint_closure G).symm ▸ Set.mem_univ _
    refine ext_of_isDominant_of_isSeparated (j ≫ f) ?_ ξ ?_
    · exact φA.property.trans ((Category.assoc _ _ _).trans
        ((congrArg (ιV ≫ ·) ψpt.property).trans hover)).symm
    · rw [← Category.assoc, q.val.asFiberHom_fiberι, value]
  -- Normalize the extension once at the identity. Its translation differences
  -- are unchanged, and rigidity now identifies it as a group homomorphism.
  let c := NeronModelInfra.schemeHomOverComp (L.one (𝟙 _)) ψpt
  let base {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) :=
    GoodReductionJacobian.schemeHomOverComp t (Category.comp_id _) c
  let π := LA.mul f ψpt (LA.inv f (base f))
  have evaluate {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (x : SchemeHomOver t f) :
      NeronModelInfra.schemeHomOverComp x π =
        LA.mul t (NeronModelInfra.schemeHomOverComp x ψpt) (LA.inv t (base t)) := by
    have constant : GoodReductionJacobian.schemeHomOverComp x.val x.property (base f) = base t := by
      apply Subtype.ext
      change x.val ≫ f ≫ c.val = t ≫ c.val
      rw [← Category.assoc, x.property]
    change GoodReductionJacobian.schemeHomOverComp x.val x.property (LA.mul f ψpt _) = _
    rw [LA.mul_natural, LA.inv_natural, constant]
    rfl
  have hπhom : IsHom L LA π := by
    apply comp_mul_eq_mul_comp_of_comp_one_eq_one_of_abelianSchemePropertyBundle k L LA hAab π
    have e : base (𝟙 _) = c := Subtype.ext (Category.id_comp _)
    rw [evaluate, e]
    exact LA.mul_inv_cancel _ _
  have hkey : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
      (a₀ : SchemeHomOver (t ≫ b) (j ≫ f)) (v : SchemeHomOver t gV),
      NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp a₀ jG) π =
        LA.nsmul _ nn a₀ := by
    intro T t a₀ v
    have h1 := forget_translation LA b t nn a₀ (v ⊚ φ)
      (translate t (baseChangePointOfBase b a₀) v ⊚ φ)
      (hφ t (baseChangePointOfBase b a₀) v)
    have atFibre (x : SchemeHomOver t gV) :
        baseChangePointToBase b (NeronModelInfra.schemeHomOverComp x φ) =
          NeronModelInfra.schemeHomOverComp (coord x) ψpt := by
      apply Subtype.ext
      change (x.val ≫ φ.val) ≫ pullback.fst (j ≫ f) b =
        (x.val ≫ pullback.fst q.val ιη) ≫ ψpt.val
      exact (Category.assoc _ _ _).trans
        ((congrArg (x.val ≫ ·) hVψ).trans (Category.assoc _ _ _).symm)
    erw [atFibre, atFibre, shift, baseChangePointToBase_ofBase] at h1
    exact normalized_translation L LA hAc (a₀ ⊚ jG) (coord v) ψpt π (LA.inv _ (base _))
      (LA.nsmul _ nn a₀) (hπhom _ _ _) evaluate h1
  -- Test on the splitting field itself. The first projection after this
  -- field extension is epi, so no covering argument on the torsor is needed.
  let r := Spec.map (CommRingCat.ofHom (algebraMap K E))
  let s := r ≫ b
  have : Epi (pullback.fst (j ≫ f) s) := by
    obtain ⟨u, hu⟩ := Spec.map_surjective s
    rw [← hu]
    have : Flat (Spec.map u) := by
      rw [HasRingHomProperty.Spec_iff (P := @Flat)]
      let : Algebra k E := u.hom.toAlgebra
      exact inferInstanceAs (Module.Flat k E)
    have : Surjective (Spec.map u) := ⟨fun x => ⟨IsLocalRing.closedPoint E, Subsingleton.elim _ x⟩⟩
    exact Flat.epi_of_flat_of_surjective _
  have hE : j ≫ π.val = LA.schemeNsmul nn := by
    let d := pullback.snd (j ≫ f) s
    let t := d ≫ r
    let x : SchemeHomOver (t ≫ b) (j ≫ f) :=
      ⟨pullback.fst _ _, pullback.condition.trans (Category.assoc _ _ _).symm⟩
    let v : SchemeHomOver t gV := ⟨d ≫ P.val, by rw [Category.assoc, P.property]⟩
    apply (cancel_epi (pullback.fst (j ≫ f) s)).mp
    have eq := congrArg Subtype.val (hkey t x v)
    rw [LA.nsmul_point_coe, NeronModelInfra.schemeHomOverComp_coe,
      NeronModelInfra.schemeHomOverComp_coe, Category.assoc] at eq
    exact eq
  refine ⟨nn, π, Module.finrank_pos, hπhom, fun t x => Subtype.ext ?_⟩
  rw [LA.nsmul_point_coe, ← hE, NeronModelInfra.schemeHomOverComp_coe,
    NeronModelInfra.schemeHomOverComp_coe, Category.assoc]

end GoodReductionJacobian.RelativeGroupLaw
