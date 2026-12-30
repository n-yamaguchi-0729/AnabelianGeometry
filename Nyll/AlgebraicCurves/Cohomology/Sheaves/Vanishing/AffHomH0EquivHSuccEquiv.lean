/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom

/-! # Sectionwise equivalences on ordered Čech cohomology -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.OModulePresheaf

theorem AffHom.nonempty_H0_equiv_and_HSucc_equiv_of_bijective
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsSeparated π]
    {F G : OModulePresheaf π} (φ : AffHom F G)
    (hφ : ∀ U : V.affineOpens, Function.Bijective (φ.app U)) (K : V.OrderedAffineCover) :
    Nonempty (F.H0 K ≃ₗ[R] G.H0 K) ∧ ∀ i : ℕ, Nonempty (F.HSucc K i ≃ₗ[R] G.HSucc K i) := by
  let e (q : ℕ) : F.cochain K q ≃ₗ[R] G.cochain K q :=
    LinearEquiv.piCongrRight fun s : K.Idx q =>
      LinearEquiv.ofBijective (φ.app (K.affineInter π s)) (hφ (K.affineInter π s))
  have comm (q : ℕ) (x : F.cochain K q) :
      e (q + 1) (F.d K q x) = G.d K q (e q x) :=
    LinearMap.congr_fun (φ.cochainMap_comp_d K q) x
  exact ⟨⟨LinearEquiv.cochainKernelEquiv (F.d K) (G.d K) e comm 0⟩,
    fun q => ⟨LinearEquiv.cochainQuotientEquiv (F.d K) (G.d K) e comm q⟩⟩

end AlgebraicGeometry.OModulePresheaf
