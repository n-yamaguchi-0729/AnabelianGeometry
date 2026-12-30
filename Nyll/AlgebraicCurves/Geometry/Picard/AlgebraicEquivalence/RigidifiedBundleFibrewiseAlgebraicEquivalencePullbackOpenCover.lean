/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd

/-! # Testing algebraic triviality on lifted geometric points -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

/-- A triviality test on the lift suffices for the original geometric point. -/
theorem descendFibreTest {R : Type u} [CommRing R] {C T U : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 _) c}
    {t : T ⟶ Spec (.of R)} {v : U ⟶ Spec (.of R)}
    {M : RigidifiedLineBundle c ε t} (f : SchemeHomOver v t)
    (h : FibrewiseAlgEquivZero (M.pullbackAlong f))
    {k : Type u} [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ U) :
    IsAlgEquivZero (fibreAt c t (s ≫ f.val))
      ((Scheme.Modules.pullback (pullback.fst (pullback.snd c t) (s ≫ f.val))).obj M.L) := by
  have sq := (IsPullback.of_hasPullback (pullback.snd c v) s).paste_horiz
    (isPullback_baseChangeSnd c f)
  let j := sq.isoPullback.inv
  have over : j ≫ fibreAt c v s = fibreAt c t (s ≫ f.val) := sq.isoPullback_inv_snd
  have eq : (j ≫ pullback.fst (pullback.snd c v) s) ≫ baseChangeSnd c f =
      pullback.fst (pullback.snd c t) (s ≫ f.val) :=
    (Category.assoc _ _ _).trans sq.isoPullback_inv_fst
  exact ((h k s).pullback j over).of_iso
    ((Scheme.Modules.pullbackComp j (pullback.fst (pullback.snd c v) s)).app
        ((M.pullbackAlong f).L) ≪≫
      (Scheme.Modules.pullbackComp _ (baseChangeSnd c f)).app M.L ≪≫
      (Scheme.Modules.pullbackCongr eq).app M.L)

theorem fibrewiseAlgEquivZero_of_pullbackAlong_openCover
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    {ι : Type u} {U : ι → Scheme.{u}} (u : ∀ i, U i ⟶ Spec (CommRingCat.of R))
    (f : ∀ i, SchemeHomOver (u i) t) [∀ i, IsOpenImmersion (f i).val]
    (hf : ∀ x : T, ∃ i, x ∈ Set.range (f i).val.base)
    (M : RigidifiedLineBundle c ε t) (h : ∀ i, FibrewiseAlgEquivZero (M.pullbackAlong (f i))) :
    FibrewiseAlgEquivZero M := by
  intro k _ _ s
  obtain ⟨i, hi⟩ := hf (s (IsLocalRing.closedPoint k))
  have sub : Set.range s.base ⊆ Set.range (f i).val.base := by
    rintro _ ⟨x, rfl⟩
    exact (Subsingleton.elim (IsLocalRing.closedPoint k) x) ▸ hi
  have test := descendFibreTest (M := M) (f i) (h i) (IsOpenImmersion.lift (f i).val s sub)
  rw [IsOpenImmersion.lift_fac] at test
  exact test

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
