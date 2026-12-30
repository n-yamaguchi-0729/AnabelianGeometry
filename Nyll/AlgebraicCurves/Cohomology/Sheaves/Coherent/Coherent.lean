/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.ModulePresheafCechFinitePushforward
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafHasDevissageStep
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.IdealAnnihilates

/-! # Dévissage of coherent modules by minimal failing support -/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.OModulePresheaf

theorem forall_coherent_of_forall_integral
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
      [IsProper π]
    (Q : Closeds V → OModulePresheaf π → Prop)
    (h0 : ∀ (Y : Closeds V) (G : OModulePresheaf π), (∀ U : V.affineOpens, Subsingleton (G.obj
      U.val)) → Q Y G)
    (hmono : ∀ (Y Y' : Closeds V) (G : OModulePresheaf π), Y' ≤ Y → Q Y' G → Q Y G)
    (hext : ∀ (Y : Closeds V) (G₁ G₂ G₃ : OModulePresheaf π), Nonempty (OModulePresheaf.AffSES G₁
      G₂ G₃) →
      G₁.IsCoherent → G₁.IsQuasicoherent → G₂.IsCoherent → G₂.IsQuasicoherent →
      G₃.IsCoherent → G₃.IsQuasicoherent →
      (Q Y G₁ → Q Y G₃ → Q Y G₂) ∧ (Q Y G₁ → Q Y G₂ → Q Y G₃) ∧ (Q Y G₂ → Q Y G₃ → Q Y G₁))
    (hInt : ∀ Z₀ : Closeds V, (Z₀ : Set V).Nonempty →
      IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme →
      (∀ Y' < Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y' → Q
        Y' G) →
      Q Z₀ (OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal
        Z₀).subschemeι)) :
    ∀ (Y : Closeds V) (F : OModulePresheaf π), F.IsCoherent → F.IsQuasicoherent → F.SupportedIn Y →
      Q Y F := by
  have : IsNoetherian V := LocallyOfFiniteType.isNoetherian π
  let bad := {Z : Closeds V | ∃ F : OModulePresheaf π, F.IsCoherent ∧ F.IsQuasicoherent ∧
    F.SupportedIn Z ∧ ¬ Q Z F}
  intro T F cf qf sf
  by_contra fails
  obtain ⟨Z, ⟨G, cg, qg, sg, failure⟩, minimal⟩ :=
    wellFounded_lt.has_min bad ⟨T, F, cf, qf, sf, fails⟩
  have below (Y : Closeds V) (lt : Y < Z) (M : OModulePresheaf π) (c : M.IsCoherent)
      (q : M.IsQuasicoherent) (s : M.SupportedIn Y) : Q Y M :=
    Classical.byContradiction fun no => minimal Y ⟨M, c, q, s, no⟩ lt
  have ne : (Z : Set V).Nonempty := by
    by_contra empty
    refine failure (h0 _ _ fun U => sg U ?_)
    rw [Set.not_nonempty_iff_eq_empty.mp empty, Set.inter_empty]
  apply failure
  refine forall_of_forall_idealAnnihilates π Z (Q Z) (h0 Z) (hext Z) ?_ G cg qg sg
  intro M c q s killed
  obtain ⟨D⟩ := hasDevissageStep π M c q Z ne s killed
  have smaller := below _ D.Z₁_lt D.G₃ D.isCoherent_G₃ D.isQuasicoherent_G₃ D.supportedIn_G₃
  have extend := hext Z _ _ _ ⟨D.ses⟩ D.isCoherent_pushforward D.isQuasicoherent_pushforward
    c q D.isCoherent_G₃ D.isQuasicoherent_G₃
  refine extend.1 (hmono _ _ _ D.Z₀_le ?_) (hmono _ _ _ D.Z₁_lt.le smaller)
  have ind := fun Y (h : Y < D.Z₀) => below Y (lt_of_lt_of_le h D.Z₀_le)
  exact forall_pushforward_of_isIntegral π D.Z₀ D.Z₀_nonempty D.isIntegral _ (h0 _) (hext _)
    (hInt _ D.Z₀_nonempty D.isIntegral ind)
    (fun Y h H a b t => hmono _ _ _ h.le (ind Y h H a b t))
    D.H D.isCoherent_pushforward D.isQuasicoherent_pushforward

end AlgebraicGeometry.OModulePresheaf
