/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafIdealFiltration
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafQuasicoherentIdealPow
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.EqZeroResBasicOpenEqZero
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

import Mathlib.RingTheory.Support
import Nyll.SchemeTheory.Cohomology.Sheaves.BasicOpenLocalization
import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType

/-! # Vanishing on the charts of an ordered cover and ideal filtration -/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.OModulePresheaf

section

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

theorem IsQuasicoherent.vanish_of_cover {F : OModulePresheaf π} (q : F.IsQuasicoherent)
    (K : V.OrderedAffineCover) (empty : ∀ i, Subsingleton (F.obj (K.U i)))
    (U : V.affineOpens) : Subsingleton (F.obj U.val) := by
  let T := {f : Γ(V, U.val) // Subsingleton (F.obj (V.basicOpen f))}
  have cover : U.val ≤ ⨆ f : T, V.basicOpen f.val := by
    intro x hx
    have top : x ∈ ⨆ i, K.U i := K.iSup_eq_top.symm ▸ (show x ∈ (⊤ : V.Opens) from trivial)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp top
    let W : V.affineOpens := ⟨K.U i, K.isAffineOpen i⟩
    obtain ⟨f, g, eq, mem⟩ := exists_basicOpen_le_affine_inter U.property W.property x ⟨hx, hi⟩
    refine Opens.mem_iSup.mpr ⟨⟨f, ?_⟩, mem⟩
    rw [eq]
    let := chartModule W g F
    have := q.localized W g
    have : Subsingleton (LocalizedModule.Away g (F.obj W.val)) :=
      LocalizedModule.subsingleton_iff_support_subset.mpr
        (by rw [(Module.support_eq_empty_iff (R := Γ(V, W.val)) (M := F.obj W.val)).mpr (empty i)]
            exact Set.empty_subset _)
    exact (IsLocalizedModule.iso (.powers g) (chartRes W g F)).surjective.subsingleton
  refine subsingleton_of_forall_eq 0 fun x =>
    eq_zero_of_forall_res_basicOpen_eq_zero q U (fun f : T => f.val) cover x fun f => ?_
  exact @Subsingleton.elim _ f.property _ _

end

theorem forall_of_forall_idealAnnihilates
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
      [IsProper π]
    (Y : Closeds V) (Q : OModulePresheaf π → Prop)
    (h0 : ∀ G : OModulePresheaf π, (∀ U : V.affineOpens, Subsingleton (G.obj U.val)) → Q G)
    (hext : ∀ (G₁ G₂ G₃ : OModulePresheaf π), Nonempty (OModulePresheaf.AffSES G₁ G₂ G₃) →
      G₁.IsCoherent → G₁.IsQuasicoherent → G₂.IsCoherent → G₂.IsQuasicoherent →
      G₃.IsCoherent → G₃.IsQuasicoherent →
      (Q G₁ → Q G₃ → Q G₂) ∧ (Q G₁ → Q G₂ → Q G₃) ∧ (Q G₂ → Q G₃ → Q G₁))
    (hann : ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y →
      OModulePresheaf.IdealAnnihilates π (Scheme.IdealSheafData.vanishingIdeal Y) G → Q G) :
    ∀ F : OModulePresheaf π, F.IsCoherent → F.IsQuasicoherent → F.SupportedIn Y → Q F := by
  intro F c q s
  have : IsNoetherian V := LocallyOfFiniteType.isNoetherian π
  let I := Scheme.IdealSheafData.vanishingIdeal Y
  let K := Scheme.OrderedAffineCover.ofCompact V
  choose exponent vanish using fun i => exists_idealPowSub_eq_bot π Y F c q s
    ⟨K.U i, K.isAffineOpen i⟩
  obtain ⟨N, large⟩ := Finite.exists_le exponent
  have stop : Q (idealPow π I F N) := by
    refine h0 _ ((isQuasicoherent_idealPow π I F N q).vanish_of_cover K ?_)
    intro i
    have b : idealPowSub π I F N (K.U i) = ⊥ :=
      bot_unique ((idealPowSub_antitone π I F (large i) _).trans_eq (vanish i))
    change Subsingleton ↥(idealPowSub π I F N (K.U i))
    rw [b]
    infer_instance
  have cp := fun n => isCoherent_idealPow π I F n c
  have qp := fun n => isQuasicoherent_idealPow π I F n q
  have down (n : ℕ) (next : Q (idealPow π I F (n + 1))) : Q (idealPow π I F n) := by
    have a := isCoherent_idealPowQuot π I F n c
    have b := isQuasicoherent_idealPowQuot π I F n q
    exact (hext _ _ _ ⟨idealPowSES π I F n⟩ (cp _) (qp _) (cp n) (qp n) a b).1 next
      (hann _ a b (supportedIn_idealPowQuot π I F n s) (idealAnnihilates_idealPowQuot π I F n))
  have start : Q (idealPow π I F 0) := by
    clear large
    induction N with
    | zero => exact stop
    | succ n ih => exact ih (down n stop)
  have c₀ : (zero π).IsCoherent := by
    intro U
    have : Finite ((zero π).obj U.val) := Finite.of_subsingleton
    exact Module.Finite.of_finite
  have q₀ : (zero π).IsQuasicoherent := fun _ _ =>
    ⟨fun _ => ⟨0, 0, Subsingleton.elim _ _⟩, fun _ _ => ⟨0, Subsingleton.elim _ _⟩⟩
  exact (hext _ _ _ ⟨idealPowZeroSES π I F⟩ c₀ q₀ (cp 0) (qp 0) c q).2.1
    (h0 _ fun _ => inferInstance) start

end AlgebraicGeometry.OModulePresheaf
