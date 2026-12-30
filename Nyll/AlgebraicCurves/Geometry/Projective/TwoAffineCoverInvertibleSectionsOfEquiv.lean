/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.Quasicoherent.TildePullback
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.SchemeTheory.Modules.OpenImmersionUnit
public import Nyll.SchemeTheory.Modules.Quasicoherent.LocallyFreeTilde
public import Nyll.SchemeTheory.Modules.Sections.FibreProductSectionsBijective
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackIsoBijectiveApp

/-!
# Descent of projective modules of rank one

Use the spectrum of the intersection as the common target of both restrictions.
A cartesian square of modules then gives a cartesian square on every open.
The restriction rule is checked on global generators of the affine models.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TensorProduct TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AffineDescent

variable {X : Scheme.{u}} {U V : X.Opens}

/-- The projection over an open where the opposite restriction is invertible. -/
private theorem projection {L A B C : X.Modules} {p : L ⟶ A} {q : L ⟶ B}
    {a : A ⟶ C} {b : B ⟶ C} (sq : IsPullback p q a b) (W : X.Opens)
    (hb : Function.Bijective (b.app W)) : Function.Bijective (p.app W) := by
  have square := sectionsSquare sq W
  have comm (x : Γ(L, W)) : a.app W (p.app W x) = b.app W (q.app W x) := by
    have e := congrArg (fun f : L ⟶ C => f.app W x) sq.w
    rw [Modules.Hom.comp_app, Modules.Hom.comp_app] at e
    exact e
  constructor
  · intro x y h
    refine Limits.Types.ext_of_isPullback square h (hb.1 ?_)
    exact (comm x).symm.trans ((congrArg (a.app W) h).trans (comm y))
  · intro x
    obtain ⟨y, hy⟩ := hb.2 (a.app W x)
    obtain ⟨z, hz, _⟩ := Limits.Types.exists_of_isPullback square x y hy.symm
    exact ⟨z, hz⟩

variable (u : IsAffineOpen U) (P : ModuleCat.{u} Γ(X, U))

private abbrev model : X.Modules := (pushforward u.fromSpec).obj (tilde P)

/-- The extension of an affine generator to the direct image on any open. -/
private def generated (W : X.Opens) (x : P) : Γ(model u P, W) :=
  tilde.toOpen P (u.fromSpec ⁻¹ᵁ W) x

private def generate : P →ₗ[Γ(X, U)] Γ(model u P, U) where
  toFun := generated u P U
  map_add' x y := map_add (tilde.toOpen P (u.fromSpec ⁻¹ᵁ U)).hom x y
  map_smul' r x := by
    let W := u.fromSpec ⁻¹ᵁ U
    let y : Γ(tilde P, W) := tilde.toOpen P W x
    have scalar : r • y = (u.fromSpec.app U r) • y := by
      rw [smul_Spec_def, u.fromSpec_app_self]
      rfl
    exact (map_smul (tilde.toOpen P W).hom r x).trans scalar

private theorem generate_bijective : Function.Bijective (generate u P) := by
  change Function.Bijective (tilde.toOpen P (u.fromSpec ⁻¹ᵁ U))
  rw [u.fromSpec_preimage_self]
  exact (tilde.isoTop P).toLinearEquiv.bijective

variable {L : X.Modules}

private def coordinates (p : L ⟶ model u P) (hp : Function.Bijective (p.app U)) :
    Γ(L, U) ≃ₗ[Γ(X, U)] P :=
  let linear : Γ(L, U) →ₗ[Γ(X, U)] Γ(model u P, U) :=
    { toFun := p.app U
      map_add' := map_add (p.app U).hom
      map_smul' := fun r x => p.app_smul r x }
  (LinearEquiv.ofBijective linear hp).trans
    (LinearEquiv.ofBijective (generate u P) (generate_bijective u P)).symm

private theorem coordinates_spec (p : L ⟶ model u P) (hp : Function.Bijective (p.app U))
    (s : Γ(L, U)) : generated u P U (coordinates u P p hp s) = p.app U s :=
  (LinearEquiv.ofBijective (generate u P) (generate_bijective u P)).apply_symm_apply _

private abbrev res (i : V ≤ U) : Γ(X, U) ⟶ Γ(X, V) :=
  X.presheaf.map (homOfLE i).op

private abbrev extend (i : V ≤ U) : ModuleCat.{u} Γ(X, V) :=
  (ModuleCat.extendScalars (res i).hom).obj P

variable (v : IsAffineOpen V) (i : V ≤ U) {Q : ModuleCat.{u} Γ(X, V)}

private def changeChart :
    (pushforward (Spec.map (res i)) ⋙ pushforward u.fromSpec).obj (tilde Q) ≅ model v Q :=
  (pushforwardComp (Spec.map (res i)) u.fromSpec).app (tilde Q) ≪≫
    (pushforwardCongr (u.map_fromSpec v (homOfLE i).op)).app (tilde Q)

private def comparison (e : extend P i ≅ Q) :
    (Modules.pullback (Spec.map (res i))).obj (tilde P) ≅ tilde Q :=
  tilde.pullbackSpecIso (res i) P ≪≫ (tilde.functor _).mapIso e

private def transition (e : extend P i ≅ Q) : model u P ⟶ model v Q :=
  (pushforward u.fromSpec).map
      ((pullbackPushforwardAdjunction (Spec.map (res i))).unit.app (tilde P)) ≫
    ((pushforward (Spec.map (res i)) ⋙ pushforward u.fromSpec).mapIso (comparison P i e) ≪≫
      changeChart u v i).hom

private theorem iso_sections {A B : X.Modules} (f : A ≅ B) (W : X.Opens) :
    Function.Bijective (f.hom.app W) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mp
  exact Modules.Hom.isIso_iff_isIso_app.mp (inferInstance : IsIso f.hom) W

private theorem transition_bijective (e : extend P i ≅ Q)
    (W : X.Opens) (h : U ⊓ W ≤ V) :
    Function.Bijective ((transition u P v i e).app W) := by
  let g := Spec.map (res i)
  have factor : g ≫ u.fromSpec = v.fromSpec := u.map_fromSpec v (homOfLE i).op
  have : IsOpenImmersion (g ≫ u.fromSpec) := by
    rw [factor]
    infer_instance
  have : IsOpenImmersion g := IsOpenImmersion.of_comp g u.fromSpec
  have inside : u.fromSpec ⁻¹ᵁ W ≤ g.opensRange := by
    intro y hy
    have hu : u.fromSpec y ∈ U := by
      exact (show u.fromSpec.opensRange ≤ U from u.opensRange_fromSpec.le) ⟨y, rfl⟩
    have hv := h (show u.fromSpec y ∈ U ⊓ W from ⟨hu, hy⟩)
    replace hv := (show V ≤ v.fromSpec.opensRange from v.opensRange_fromSpec.ge) hv
    obtain ⟨z, hz⟩ := hv
    rw [← factor] at hz
    exact ⟨z, u.fromSpec.isOpenEmbedding.injective hz⟩
  unfold transition
  rw [Modules.Hom.comp_app, pushforward_map_app]
  let f := ((pushforward g ⋙ pushforward u.fromSpec).mapIso (comparison P i e) ≪≫
    changeChart u v i)
  have hb := bijective_unit_app_of_le_opensRange g (tilde P) _ inside
  exact (iso_sections f W).comp hb

private def tensorGenerator (x : P) : extend P i :=
  (ModuleCat.extendRestrictScalarsAdj (res i).hom).unit.app P x

private theorem comparison_top (e : extend P i ≅ Q) (x : P) :
    (comparison P i e).hom.app ⊤
      (((pullbackPushforwardAdjunction (Spec.map (res i))).unit.app (tilde P)).app ⊤
        (tilde.toOpen P ⊤ x)) = tilde.toOpen Q ⊤ (e.hom (tensorGenerator P i x)) := by
  let g := Spec.map (res i)
  let y := ((pullbackPushforwardAdjunction g).unit.app (tilde P)).app ⊤ (tilde.toOpen P ⊤ x)
  have base : (tilde.pullbackSpecIso (res i) P).hom.app ⊤ y =
      tilde.toOpen (extend P i) ⊤ (tensorGenerator P i x) :=
    AlgebraicGeometry.pullbackTildeIso_hom_app_unit_toOpen _ _ (res i) P x
  unfold comparison
  erw [Iso.trans_hom, Modules.Hom.comp_app]
  exact (congrArg (fun z => (tilde.map e.hom).app ⊤ z) base).trans
    (ConcreteCategory.congr_hom (tilde.toOpen_map_app e.hom ⊤) (tensorGenerator P i x))

private theorem transition_top (e : extend P i ≅ Q) (x : P) :
    (transition u P v i e).app ⊤ (generated u P ⊤ x) =
      generated v Q ⊤ (e.hom (tensorGenerator P i x)) := by
  have move (y : Q) : (changeChart (Q := Q) u v i).hom.app ⊤
      (tilde.toOpen Q ⊤ y) = generated v Q ⊤ y := by
    simp only [changeChart, Iso.trans_hom, Modules.Hom.comp_app]
    rfl
  unfold transition
  rw [Iso.trans_hom, Modules.Hom.comp_app, Modules.Hom.comp_app]
  exact (congrArg (fun z => (changeChart (Q := Q) u v i).hom.app ⊤ z)
    (comparison_top P i e x)).trans (move _)

private theorem natural {A B : X.Modules} (f : A ⟶ B) {Y Z : X.Opens}
    (j : Y ≤ Z) (x : Γ(A, Z)) :
    f.app Y (A.presheaf.map (homOfLE j).op x) =
      B.presheaf.map (homOfLE j).op (f.app Z x) :=
  ConcreteCategory.congr_hom (f.mapPresheaf.naturality (homOfLE j).op) x

/-- The same computation governs both sides, with arbitrary overlap coordinates. -/
private theorem restriction_rule (e : extend P i ≅ Q)
    (p : L ⟶ model u P) (q : L ⟶ model v Q)
    (h : p ≫ transition u P v i e = q)
    (hp : Function.Bijective (p.app U)) (hq : Function.Bijective (q.app V))
    (s : Γ(L, U)) :
    coordinates v Q q hq (L.presheaf.map (homOfLE i).op s) =
      e.hom (tensorGenerator P i (coordinates u P p hp s)) := by
  let a := transition u P v i e
  let x := coordinates u P p hp s
  have gens : (model u P).presheaf.map (homOfLE i).op (p.app U s) =
      (model u P).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (generated u P ⊤ x) := by
    rw [← coordinates_spec u P p hp s]
    rfl
  apply (generate_bijective v Q).1
  let t := L.presheaf.map (homOfLE i).op s
  refine (coordinates_spec v Q q hq t).trans ?_
  have step : q.app V t = a.app V (p.app V t) := by
    rw [← h, Modules.Hom.comp_app]
    rfl
  refine step.trans ?_
  unfold t
  rw [natural p, gens, natural a]
  exact congrArg (fun z => (model v Q).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op z)
    (transition_top u P v i e x)

/-- Transport a local model along the canonical identification with the affine spectrum. -/
private theorem chart_rank (p : L ⟶ model u P)
    (hp : ∀ W : X.Opens, W ≤ U → Function.Bijective (p.app W))
    (rank : IsLocallyFreeOfRank 1 (tilde P)) :
    IsLocallyFreeOfRank 1 ((Modules.pullback U.ι).obj L) := by
  obtain ⟨ident⟩ := nonempty_pullback_iso_of_bijective_app_of_le_opensRange
    u.fromSpec (tilde P) L p fun W h => hp W (h.trans_eq u.opensRange_fromSpec)
  have fac : u.isoSpec.hom ≫ u.fromSpec = U.ι := by
    rw [← u.isoSpec_inv_ι, Iso.hom_inv_id_assoc]
  let localIso := (pullbackCongr fac).symm.app L ≪≫
    (pullbackComp u.isoSpec.hom u.fromSpec).symm.app L ≪≫
    (Modules.pullback u.isoSpec.hom).mapIso ident
  exact IsLocallyFreeOfRank.of_iso localIso.symm (rank.pullback u.isoSpec.hom)

include u in
private theorem glue {T : X.Opens} (t : IsAffineOpen T)
    (w : IsAffineOpen (U ⊓ T)) (cover : U ⊔ T = ⊤)
    (N : ModuleCat.{u} Γ(X, T)) (D : ModuleCat.{u} Γ(X, U ⊓ T))
    (left : extend P (inf_le_left : U ⊓ T ≤ U) ≅ D)
    (right : extend N (inf_le_right : U ⊓ T ≤ T) ≅ D)
    (rankU : IsLocallyFreeOfRank 1 (tilde P))
    (rankT : IsLocallyFreeOfRank 1 (tilde N)) :
    ∃ L : X.Modules, Modules.IsInvertible L ∧
      ∃ (f : Γ(L, U) ≃ₗ[Γ(X, U)] P) (g : Γ(L, T) ≃ₗ[Γ(X, T)] N)
        (k : Γ(L, U ⊓ T) ≃ₗ[Γ(X, U ⊓ T)] D),
        (∀ x, k (L.presheaf.map (homOfLE (inf_le_left : U ⊓ T ≤ U)).op x) =
          left.hom (tensorGenerator P inf_le_left (f x))) ∧
        (∀ y, k (L.presheaf.map (homOfLE (inf_le_right : U ⊓ T ≤ T)).op y) =
          right.hom (tensorGenerator N inf_le_right (g y))) := by
  let a := transition u P w inf_le_left left
  let b := transition t N w inf_le_right right
  let M := Limits.pullback a b
  let p := Limits.pullback.fst a b
  let q := Limits.pullback.snd a b
  have square : IsPullback p q a b := IsPullback.of_hasPullback a b
  have hp (W : X.Opens) (h : W ≤ U) : Function.Bijective (p.app W) :=
    projection square W (transition_bijective t N w inf_le_right right W
      (le_inf (inf_le_right.trans h) inf_le_left))
  have hq (W : X.Opens) (h : W ≤ T) : Function.Bijective (q.app W) :=
    projection square.flip W (transition_bijective u P w inf_le_left left W
      (inf_le_inf_left U h))
  have hk : Function.Bijective ((p ≫ a).app (U ⊓ T)) := by
    rw [Modules.Hom.comp_app]
    exact (transition_bijective u P w inf_le_left left (U ⊓ T) inf_le_right).comp
      (hp _ inf_le_left)
  refine ⟨M, ?_, coordinates u P p (hp _ le_rfl), coordinates t N q (hq _ le_rfl),
    coordinates w D (p ≫ a) hk, restriction_rule u P w inf_le_left left p _ rfl _ _,
    restriction_rule t N w inf_le_right right q _ square.w.symm _ _⟩
  apply (isLocallyFreeOfRank_one_iff_isInvertible _).mp
  apply IsLocallyFreeOfRank.of_forall_exists_opens
  intro x
  have hx : x ∈ U ⊔ T := cover.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
  exact (Opens.mem_sup.mp hx).elim
    (fun h => ⟨U, h, chart_rank u P p hp rankU⟩)
    (fun h => ⟨T, h, chart_rank t N q hq rankT⟩)

end AffineDescent

open AffineDescent

theorem exists_isInvertible_sectionsOf_equiv_of_projective
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    (P0 : Type u) [AddCommGroup P0] [Module (𝒱.cover c).A0 P0]
    [Module.Projective (𝒱.cover c).A0 P0] [Module.Finite (𝒱.cover c).A0 P0]
    (P1 : Type u) [AddCommGroup P1] [Module (𝒱.cover c).A1 P1]
    [Module.Projective (𝒱.cover c).A1 P1] [Module.Finite (𝒱.cover c).A1 P1]
    (hrk0 : ∀ (K : Type u) [Field K] [Algebra (𝒱.cover c).A0 K],
      Module.finrank K (K ⊗[(𝒱.cover c).A0] P0) = 1)
    (hrk1 : ∀ (K : Type u) [Field K] [Algebra (𝒱.cover c).A1 K],
      Module.finrank K (K ⊗[(𝒱.cover c).A1] P1) = 1)
    (σ : let : Algebra (𝒱.cover c).A0 (𝒱.cover c).A01 := (𝒱.cover c).ρ0.toRingHom.toAlgebra
         let : Algebra (𝒱.cover c).A1 (𝒱.cover c).A01 := (𝒱.cover c).ρ1.toRingHom.toAlgebra
         ((𝒱.cover c).A01 ⊗[(𝒱.cover c).A0] P0) ≃ₗ[(𝒱.cover c).A01]
           ((𝒱.cover c).A01 ⊗[(𝒱.cover c).A1] P1)) :
    let : Algebra (𝒱.cover c).A0 (𝒱.cover c).A01 := (𝒱.cover c).ρ0.toRingHom.toAlgebra
    let : Algebra (𝒱.cover c).A1 (𝒱.cover c).A01 := (𝒱.cover c).ρ1.toRingHom.toAlgebra
    ∃ (L : X.Modules), Scheme.Modules.IsInvertible L ∧
      ∃ (e0 : (𝒱.sectionsOf c L).M0 ≃ₗ[(𝒱.cover c).A0] P0)
        (e1 : (𝒱.sectionsOf c L).M1 ≃ₗ[(𝒱.cover c).A1] P1)
        (e01 : (𝒱.sectionsOf c L).M01 ≃ₗ[(𝒱.cover c).A01]
          ((𝒱.cover c).A01 ⊗[(𝒱.cover c).A0] P0)),
        (∀ m, e01 ((𝒱.sectionsOf c L).r0 m) = (1 : (𝒱.cover c).A01) ⊗ₜ[(𝒱.cover c).A0] e0 m) ∧
        (∀ m, σ (e01 ((𝒱.sectionsOf c L).r1 m)) = (1 : (𝒱.cover c).A01) ⊗ₜ[(𝒱.cover c).A1] e1 m)
          := by
  let : Module Γ(X, 𝒱.U0) P0 := ‹Module (𝒱.cover c).A0 P0›
  let : Module Γ(X, 𝒱.U1) P1 := ‹Module (𝒱.cover c).A1 P1›
  let P := ModuleCat.of Γ(X, 𝒱.U0) P0
  let N := ModuleCat.of Γ(X, 𝒱.U1) P1
  let j : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0 := inf_le_left
  let k : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1 := inf_le_right
  let := (𝒱.cover c).ρ0.toRingHom.toAlgebra
  let := (𝒱.cover c).ρ1.toRingHom.toAlgebra
  let e : extend N k ≅ extend P j := σ.symm.toModuleIso
  have rankP : IsLocallyFreeOfRank 1 (tilde P) := by
    have : Module.Finite Γ(X, 𝒱.U0) P := ‹Module.Finite (𝒱.cover c).A0 P0›
    have : Module.Projective Γ(X, 𝒱.U0) P := ‹Module.Projective (𝒱.cover c).A0 P0›
    exact isLocallyFreeOfRank_tilde (R := Γ(X, 𝒱.U0)) P 1 hrk0
  have rankN : IsLocallyFreeOfRank 1 (tilde N) := by
    have : Module.Finite Γ(X, 𝒱.U1) N := ‹Module.Finite (𝒱.cover c).A1 P1›
    have : Module.Projective Γ(X, 𝒱.U1) N := ‹Module.Projective (𝒱.cover c).A1 P1›
    exact isLocallyFreeOfRank_tilde (R := Γ(X, 𝒱.U1)) N 1 hrk1
  obtain ⟨L, line, f, g, d, first, second⟩ :=
    glue 𝒱.isAffineOpen_U0 P 𝒱.isAffineOpen_U1 𝒱.isAffineOpen_inf 𝒱.sup_eq_top N
      (extend P j) (Iso.refl _) e rankP rankN
  refine ⟨L, line, f, g, d, first, fun y => ?_⟩
  exact (congrArg σ (second y)).trans (σ.apply_symm_apply _)

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
