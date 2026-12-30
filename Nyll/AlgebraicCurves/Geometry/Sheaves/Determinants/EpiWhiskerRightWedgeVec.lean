/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.ExteriorPower.Wedge
public import Nyll.SchemeTheory.Modules.Exactness
public import Nyll.SchemeTheory.Modules.LocalMorphisms
public import Nyll.SchemeTheory.Modules.Frames.LocallyFreeBasis
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerTopBasis

/-! Surjectivity of the exterior product with a vector. -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A generating list need not be independent. Present the module by a free
module of that size and descend the generator of its top exterior power. -/
theorem top_wedge_span {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    {m : ℕ} (v : Fin m → M) (gen : Submodule.span A (Set.range v) = ⊤) :
    Submodule.span A {exteriorPower.ιMulti A m v} = ⊤ := by
  let b := Pi.basisFun A (Fin m)
  let q := b.constr A v
  have onto : Function.Surjective q := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← gen, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨b j, b.constr_basis A v j⟩
  have surj : Function.Surjective (exteriorPower.map m q) :=
    exteriorPower.map_surjective onto
  apply top_unique
  intro z _
  obtain ⟨y, rfl⟩ := surj z
  have mem : y ∈ Submodule.span A {exteriorPower.ιMulti A m b} := by
    rw [Stacks.ExteriorPower.span_ιMulti_eq_top b]
    exact Submodule.mem_top
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp mem
  rw [_root_.map_smul, exteriorPower.map_apply_ιMulti,
    show q ∘ b = v from funext (b.constr_basis A v)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private theorem append_lift_spans {A M N L : Type u} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup L] [Module A L] {n : ℕ}
    (i : M →ₗ[A] N) (p : N →ₗ[A] L) (lift : ∀ y, p y = 0 → ∃ x, i x = y)
    (b : Module.Basis (Fin n) A M) (c : Module.Basis (Fin 1) A L) (t : N)
    (ht : p t = c 0) :
    Submodule.span A (Set.range (Fin.append (i ∘ b) (fun _ : Fin 1 => t))) = ⊤ := by
  let P := Submodule.span A (Set.range (Fin.append (i ∘ b) (fun _ : Fin 1 => t)))
  have inside : ⊤ ≤ P.comap i := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change i (b j) ∈ P
    exact Submodule.subset_span ⟨Fin.castAdd 1 j, Fin.append_left _ _ j⟩
  have last : t ∈ P :=
    Submodule.subset_span ⟨Fin.natAdd n 0, Fin.append_right _ _ 0⟩
  apply top_unique
  intro y _
  let a := c.repr (p y) 0
  have coord : a • c 0 = p y := by
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, a] using
      c.sum_repr (p y)
  obtain ⟨x, hx⟩ := lift (y - a • t) (by rw [map_sub, _root_.map_smul, ht, coord, sub_self])
  have mem : i x ∈ P := inside (Submodule.mem_top (x := x))
  rw [hx] at mem
  have sum := P.add_mem mem (P.smul_mem a last)
  rwa [sub_add_cancel] at sum

theorem epi_whiskerRight_wedgeVec_of_shortExact {X :
  Scheme.{u}} {n : ℕ} (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (h₁ : Scheme.Modules.IsLocallyFreeOfRank n S.X₁) (h₃ : Scheme.Modules.IsInvertible S.X₃) :
    Epi (((Scheme.Modules.sheafifiedExteriorPower X n).map S.f ▷ S.X₂) ≫
      Scheme.Modules.wedgeVec n S.X₂) := by
  have : Mono S.f := hS.mono_f
  let θ := ((presheafExteriorPower X n).map S.f.val ▷ S.X₂.val) ≫
    PresheafOfModules.wedgeVec n S.X₂.val
  have epi : Epi ((sheafify X).map θ) := by
    change Epi ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map θ)
    apply epi_sheafification_map_of_locallySurjective θ
    intro U s x hx
    obtain ⟨B, hB, _, bases⟩ := h₁.exists_basis x
    obtain ⟨C, hC, u, frames⟩ := h₃.exists_basis_one x
    let T := U ⊓ B ⊓ C
    have j : T ≤ C := inf_le_right
    obtain ⟨V, k, hV, t, ht⟩ := (Hom.epi_iff_locallySurjective S.g).mp hS.epi_g T
      (S.X₃.presheaf.map (homOfLE j).op u) x ⟨⟨hx, hB⟩, hC⟩
    obtain ⟨b, _⟩ := bases V (k.trans (inf_le_left.trans inf_le_right))
    obtain ⟨c, hc⟩ := frames V (k.trans j)
    let i := PresheafOfModules.ExteriorPower.appₗ S.f.val (op V)
    let p := PresheafOfModules.ExteriorPower.appₗ S.g.val (op V)
    have pt : p t = c 0 := by
      change S.g.app V t = _
      rw [ht, hc, ← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp,
        Subsingleton.elim (homOfLE k ≫ homOfLE j) (homOfLE (k.trans j))]
    have gen := append_lift_spans i p
      (exists_app_eq_of_exact_of_app_eq_zero S hS.exact V) b c t pt
    let q : TensorProduct Γ(X, V) (⋀[Γ(X, V)]^n Γ(S.X₁, V)) Γ(S.X₂, V) →ₗ[Γ(X, V)]
        ⋀[Γ(X, V)]^(n + 1) Γ(S.X₂, V) := (θ.app (op V)).hom
    have onto : Function.Surjective q := by
      apply LinearMap.range_eq_top.mp
      apply top_unique
      erw [← top_wedge_span _ gen, Submodule.span_singleton_le_iff_mem]
      refine ⟨TensorProduct.tmul _ (exteriorPower.ιMulti Γ(X, V) n b) t, ?_⟩
      change exteriorPower.mulVec Γ(X, V) Γ(S.X₂, V) n
        (exteriorPower.map n i (exteriorPower.ιMulti Γ(X, V) n b)) t = _
      erw [exteriorPower.map_apply_ιMulti, exteriorPower.mulVec_ιMulti]; rfl
    refine ⟨V, k.trans (inf_le_left.trans inf_le_left), hV, ?_⟩
    have surj : Function.Surjective (θ.app (op V)) := onto
    exact surj _
  rw [whiskerRight_exteriorPower_map_comp_wedgeVec]
  have mu : IsIso (Functor.LaxMonoidal.μ (sheafify X)
      ((presheafExteriorPower X n).obj S.X₁.val) S.X₂.val) :=
    (Functor.Monoidal.μIso (sheafify X) _ _).isIso_hom
  exact epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom
    (whiskerLeftIso (det n S.X₁) S.X₂.sheafifyValIso.symm)))
    (epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ mu) epi)

end AlgebraicGeometry.Scheme.Modules
