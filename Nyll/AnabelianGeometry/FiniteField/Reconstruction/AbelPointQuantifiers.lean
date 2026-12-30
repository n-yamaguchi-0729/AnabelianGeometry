/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelChartQuantifiers
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPointFamily

/-! # Chart-independent quantification over moving points -/

public section

namespace AlgebraicCurve.Constructible

open Filter

universe u

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}

theorem PointFamily.equal (R : Place K F) {P Q : I → Place K F}
    (hP : PointFamily x P) (hQ : PointFamily x Q) :
    Family x (fun i => P i = Q i) := by
  classical
  obtain ⟨S, _, hs⟩ := exists_chart R ∅
  have h₁ := (hP.on_chart S).inter (hQ.on_chart S)
  have h₂ := Family.all_finset S (fun a _ => (hP.eval a).equal (hQ.eval a))
  have hf := eventually_cofinite.mp (eventually_chart K S)
  have h₃ := Family.some_finset hf.toFinset
    (fun T _ => (hP.fiber T).inter (hQ.fiber T))
  refine h₁.branch h₂ h₃ ?_ ?_
  · rintro i ⟨hp, hq⟩
    constructor
    · intro he a _
      exact congrArg (fun T : Place K F => T.evalAt a) he
    · intro h
      have he : character K S ⟨P i, hp⟩ = character K S ⟨Q i, hq⟩ :=
        AlgHom.adjoin_ext fun a ha => h a ha
      exact congrArg Subtype.val (hs.bijective.injective he)
  · intro i hi
    constructor
    · intro he
      have hn : P i ∉ chart K S := fun hp => hi ⟨hp, he ▸ hp⟩
      exact ⟨P i, hf.mem_toFinset.mpr hn, rfl, he.symm⟩
    · rintro ⟨T, _, hp, hq⟩
      exact hp.trans hq.symm

namespace Family

variable {p : I → Place K F → Prop}

theorem exists_point (R : Place K F)
    (h : ∀ {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
      (v : J → I) (P : J → Place K F), Coordinates y x v → PointFamily y P →
        Family y (fun j => p (v j) (P j))) :
    Family x (fun i => ∃ P, p i P) := by
  obtain ⟨S, _, hs⟩ := exists_chart R ∅
  apply hs.exists_place
  · exact h Prod.fst (fun iP : I × chart K S => iP.2.val) (Coordinates.fst _ _)
      (hs.point_family.subst (Coordinates.snd _ _))
  · exact fun P _ => h id (fun _ => P) (Coordinates.identity x) (PointFamily.const x P)

theorem forall_point (R : Place K F)
    (h : ∀ {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
      (v : J → I) (P : J → Place K F), Coordinates y x v → PointFamily y P →
        Family y (fun j => p (v j) (P j))) :
    Family x (fun i => ∀ P, p i P) := by
  obtain ⟨S, _, hs⟩ := exists_chart R ∅
  apply hs.forall_place
  · exact h Prod.fst (fun iP : I × chart K S => iP.2.val) (Coordinates.fst _ _)
      (hs.point_family.subst (Coordinates.snd _ _))
  · exact fun P _ => h id (fun _ => P) (Coordinates.identity x) (PointFamily.const x P)

theorem eventually_point (R : Place K F)
    (h : ∀ {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
      (v : J → I) (P : J → Place K F), Coordinates y x v → PointFamily y P →
        Family y (fun j => p (v j) (P j))) :
    Family x (fun i => ∀ᶠ P in cofinite, p i P) := by
  obtain ⟨S, _, hs⟩ := exists_chart R ∅
  exact hs.eventually_place R
    (h Prod.fst (fun iP : I × chart K S => iP.2.val) (Coordinates.fst _ _)
      (hs.point_family.subst (Coordinates.snd _ _)))

end Family

end AlgebraicCurve.Constructible
