/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Exactness
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
import Nyll.SchemeTheory.Modules.Frames.FrameBridge
import StacksFrontier.AlgebraicGeometry.Cohomology.Cech.TwoAffineCoverFirstVanishing
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.BasicOpenUnionSections

/-! # Lifting sections by a principal-open ideal -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite Stacks.Cohomology.TwoCover

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A pair of local solutions with matching restrictions solves the lifting problem. -/
private theorem liftMatched {M N : X.Modules} (g : M ⟶ N) (U V : X.Opens)
    (s : Γ(N, U ⊔ V)) (a : Γ(M, U)) (b : Γ(M, V))
    (ha : g.app U a = N.presheaf.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op s)
    (hb : g.app V b = N.presheaf.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op s)
    (matchUV : M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a =
      M.presheaf.map (homOfLE inf_le_right).op b) :
    ∃ m, g.app (U ⊔ V) m = s := by
  let W := pairCover U V
  let inc (i) : W i ⟶ U ⊔ V := homOfLE ((le_iSup W i).trans (iSup_pairCover U V).ge)
  let F : TopCat.Sheaf Ab X.carrier := ⟨M.presheaf, M.isSheaf⟩
  let t : ∀ i, F.obj.obj (op (W i)) := fun ⟨i⟩ =>
    Fin.cases (motive := fun j : Fin 2 => Γ(M, W ⟨j⟩)) a
      (Fin.cases (motive := fun j : Fin 1 => Γ(M, W ⟨j.succ⟩)) b (fun k => Fin.elim0 k)) i
  have compatible : TopCat.Presheaf.IsCompatible F.obj W t := by
    intro i j
    rcases eq_i₀_or_eq_i₁ i with rfl | rfl <;> rcases eq_i₀_or_eq_i₁ j with rfl | rfl
    · rfl
    · exact matchUV
    · let k := (homOfLE (inf_comm V U).le).op
      exact ((PresheafOfModules.map_comp_apply M.val (homOfLE (inf_le_right : U ⊓ V ≤
        V)).op k b).trans
        (congrArg (M.presheaf.map k) matchUV.symm)).trans
          (PresheafOfModules.map_comp_apply M.val (homOfLE (inf_le_left : U ⊓ V ≤ U)).op k a).symm
    · rfl
  obtain ⟨m, restrict, _⟩ :=
    F.existsUnique_gluing' W (U ⊔ V) inc (iSup_pairCover U V).le t compatible
  refine ⟨m, TopCat.Sheaf.eq_of_locally_eq' (C := Ab) ⟨N.presheaf, N.isSheaf⟩ W (U ⊔ V)
    inc (iSup_pairCover U V).le _ _ ?_⟩
  intro i
  refine (PresheafOfModules.naturality_apply g.val (inc i).op m).symm.trans
    ((congrArg (g.app (W i)) (restrict i)).trans ?_)
  rcases eq_i₀_or_eq_i₁ i with rfl | rfl
  · exact ha
  · exact hb

/-- Lift a prescribed section from two solutions by splitting their difference. -/
theorem lift_of_split_difference (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (W₀ W₁ : X.Opens)
    (hH1 : ∀ δ : Γ(S.X₁, W₀ ⊓ W₁), ∃ (a : Γ(S.X₁, W₀)) (b : Γ(S.X₁, W₁)),
      δ = S.X₁.presheaf.map (homOfLE inf_le_left).op a - S.X₁.presheaf.map (homOfLE
        inf_le_right).op b)
    (s : Γ(S.X₃, W₀ ⊔ W₁))
    (left : ∃ x, S.g.app W₀ x = S.X₃.presheaf.map (homOfLE le_sup_left).op s)
    (right : ∃ y, S.g.app W₁ y = S.X₃.presheaf.map (homOfLE le_sup_right).op s) :
    ∃ m, S.g.app (W₀ ⊔ W₁) m = s := by
  obtain ⟨x, hx⟩ := left
  obtain ⟨y, hy⟩ := right
  have := hS.mono_f
  let i := (homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀)).op
  let j := (homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁)).op
  let u := (homOfLE (le_sup_left : W₀ ≤ W₀ ⊔ W₁)).op
  let v := (homOfLE (le_sup_right : W₁ ≤ W₀ ⊔ W₁)).op
  have kernel : S.g.app (W₀ ⊓ W₁) (S.X₂.presheaf.map i x - S.X₂.presheaf.map j y) = 0 := by
    rw [map_sub, sub_eq_zero]
    erw [PresheafOfModules.naturality_apply S.g.val i x,
      PresheafOfModules.naturality_apply S.g.val j y, hx, hy,
      ← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]
    rfl
  obtain ⟨d, hd⟩ := exists_app_eq_of_exact_of_app_eq_zero S hS.exact _ _ kernel
  obtain ⟨a, b, split⟩ := hH1 d
  have adjust {W : X.Opens} (m : Γ(S.X₂, W)) (z : Γ(S.X₁, W)) :
      S.g.app W (m - S.f.app W z) = S.g.app W m := by
    rw [map_sub]
    change S.g.app W m - (S.f ≫ S.g).app W z = _
    rw [S.zero]
    exact sub_zero _
  refine liftMatched S.g W₀ W₁ s (x - S.f.app W₀ a) (y - S.f.app W₁ b)
    ((adjust x a).trans hx) ((adjust y b).trans hy) ?_
  rw [map_sub, map_sub, sub_eq_sub_iff_sub_eq_sub]
  rw [← hd, split, map_sub]
  exact congrArg₂ (· - ·) (PresheafOfModules.naturality_apply S.f.val i a)
    (PresheafOfModules.naturality_apply S.f.val j b)


open LocalTrivialization (rM rO rM_rM rM_self rM_smul)
open Stacks.AlgebraicGeometry.BasicOpenUnion (resO_resO)

private theorem clear_on_overlap (M : X.Modules) [M.IsQuasicoherent]
    {U V W : X.Opens} (i : V ≤ U) (j : W ≤ V) (hV : IsAffineOpen V)
    (a : Γ(X, U)) (overlap : X.basicOpen (rO i a) = W) (d : Γ(M, W)) :
    ∃ (n : ℕ) (x : Γ(M, V)), rM M j x = rO (j.trans i) (a ^ n) • d := by
  subst W
  obtain ⟨n, x, hx⟩ := (basicOpenLocalization_of_isQuasicoherent M ⟨V, hV⟩ (rO i a)).1 d
  refine ⟨n, x, ?_⟩
  unfold rO
  rw [← resO_resO (X := X) i j,
    map_pow (X.presheaf.map (homOfLE i).op).hom]
  exact hx

private theorem split_on_pair (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (a b : Γ(X, U)) (cop : IsCoprime a b)
    (d : Γ(M, X.basicOpen a ⊓ X.basicOpen b)) :
    ∃ (x : Γ(M, X.basicOpen a)) (y : Γ(M, X.basicOpen b)),
      d = rM M inf_le_left x - rM M inf_le_right y := by
  let i := X.basicOpen_le a
  let j := X.basicOpen_le b
  obtain ⟨n, y, hy⟩ := clear_on_overlap M j inf_le_right (hU.basicOpen b) a
    ((X.basicOpen_res a (homOfLE j).op).trans (inf_comm _ _)) d
  obtain ⟨m, x, hx⟩ := clear_on_overlap M i inf_le_left (hU.basicOpen a) b
    (X.basicOpen_res b (homOfLE i).op) d
  have pow : IsCoprime (a ^ n) (b ^ m) := by apply IsCoprime.pow; exact cop
  obtain ⟨r, s, eq⟩ := pow
  let k : X.basicOpen a ⊓ X.basicOpen b ≤ U := inf_le_left.trans i
  refine ⟨rO i s • x, -(rO j r • y), ?_⟩
  have neg (z : Γ(M, X.basicOpen b)) :
      rM M (inf_le_right : X.basicOpen a ⊓ X.basicOpen b ≤ _) (-z) =
        -rM M inf_le_right z := by rw [rM, map_neg]
  rw [neg, sub_neg_eq_add, rM_smul, rM_smul]
  unfold rO
  rw [resO_resO, resO_resO, hx, hy,
    ← mul_smul, ← mul_smul, add_comm, ← add_smul]
  let ρ := (X.presheaf.map (homOfLE k).op).hom
  change d = (ρ r * ρ (a ^ n) + ρ s * ρ (b ^ m)) • d
  rw [← map_mul, ← map_mul, ← map_add, eq, map_one, one_smul]

private def liftsAt {M N : X.Modules} (g : M ⟶ N) {U : X.Opens} (s : Γ(N, U))
    (V : X.Opens) : Prop :=
  ∀ i : V ≤ U, ∃ t, g.app V t = rM N i s

private theorem liftsAt_mono {M N : X.Modules} {g : M ⟶ N} {U : X.Opens} {s : Γ(N, U)}
    {V W : X.Opens} (h : liftsAt g s V) (j : W ≤ V) (i : V ≤ U) : liftsAt g s W := by
  obtain ⟨t, ht⟩ := h i
  intro _
  exact ⟨rM M j t, (PresheafOfModules.naturality_apply g.val (homOfLE j).op t).trans
    ((congrArg (rM N j) ht).trans (rM_rM N i j s))⟩

private theorem add_lifts (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(S.X₃, U))
    (a b : Γ(X, U)) (ha : liftsAt S.g s (X.basicOpen a))
    (hb : liftsAt S.g s (X.basicOpen b)) : liftsAt S.g s (X.basicOpen (a + b)) := by
  let V := X.basicOpen (a + b)
  let i := X.basicOpen_le (a + b)
  let c := rO i a
  let d := rO i b
  have unit : IsUnit (c + d) := by
    change IsUnit ((X.presheaf.map (homOfLE i).op).hom a + (X.presheaf.map (homOfLE i).op).hom b)
    rw [← map_add]
    exact RingedSpace.isUnit_res_basicOpen X.toRingedSpace (a + b)
  obtain ⟨t, ht⟩ := unit.exists_left_inv
  have cop : IsCoprime c d := ⟨t, t, (mul_add _ _ _).symm.trans ht⟩
  have aff : IsAffineOpen V := hU.basicOpen _
  have cover : X.basicOpen c ⊔ X.basicOpen d = V := by
    refine le_antisymm (sup_le (X.basicOpen_le c) (X.basicOpen_le d)) ?_
    intro x hx
    have one := (aff.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ (c + d)).mp
      (show x ∈ X.basicOpen (c + d) by rw [X.basicOpen_of_isUnit unit]; exact hx)
    by_cases first : x ∈ X.basicOpen c
    · exact Or.inl first
    refine Or.inr ((aff.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ d).mpr fun bad => one ?_)
    exact (aff.primeIdealOf ⟨x, hx⟩).asIdeal.add_mem
      (not_not.mp (mt (aff.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ c).mpr first)) bad
  have hc := liftsAt_mono ha ((X.basicOpen_res a (homOfLE i).op).le.trans inf_le_right)
    (X.basicOpen_le a)
  have hd := liftsAt_mono hb ((X.basicOpen_res b (homOfLE i).op).le.trans inf_le_right)
    (X.basicOpen_le b)
  change liftsAt S.g s V
  rw [← cover]
  intro k
  apply lift_of_split_difference S hS _ _ (split_on_pair S.X₁ aff c d cop) (rM S.X₃ k s)
  · change ∃ x, S.g.app _ x = rM S.X₃ le_sup_left (rM S.X₃ k s)
    rw [rM_rM]
    exact hc (le_sup_left.trans k)
  · change ∃ x, S.g.app _ x = rM S.X₃ le_sup_right (rM S.X₃ k s)
    rw [rM_rM]
    exact hd (le_sup_right.trans k)

/-- The functions admitting a lift on their principal open form an ideal.
Local surjectivity prevents this ideal from lying in a maximal ideal. -/
theorem surjective_app_of_shortExact_of_locallyTrivial
    {X : Scheme.{u}} (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (htriv : ∀ p : X, ∃ W : X.Opens, p ∈ W ∧
      Nonempty ((Scheme.Modules.pullback W.ι).obj S.X₁ ≅ SheafOfModules.unit
          W.toScheme.ringCatSheaf))
    (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (S.g.app U) := by
  have : S.X₁.IsQuasicoherent := S.X₁.isQuasicoherent_of_locallyTrivial htriv
  intro s
  let I : Ideal Γ(X, U) :=
    { carrier := {a | liftsAt S.g s (X.basicOpen a)}
      zero_mem' := by
        change liftsAt S.g s (X.basicOpen (0 : Γ(X, U)))
        rw [Scheme.basicOpen_zero]
        intro i
        let F : TopCat.Sheaf Ab X.carrier := ⟨S.X₃.presheaf, S.X₃.isSheaf⟩
        exact ⟨0, F.eq_of_locally_eq' (fun j : PEmpty.{u + 1} => j.elim) ⊥
          (fun j => j.elim) bot_le _ _ (fun j => j.elim)⟩
      add_mem' := fun {a b} => add_lifts S hS hU s a b
      smul_mem' := fun r a ha =>
        liftsAt_mono ha ((X.basicOpen_mul r a).le.trans inf_le_right) (X.basicOpen_le a) }
  have top : I = ⊤ := by
    by_contra proper
    obtain ⟨m, max, sub⟩ := Ideal.exists_le_maximal I proper
    let p : PrimeSpectrum Γ(X, U) := ⟨m, max.isPrime⟩
    let x := hU.fromSpec.base p
    have hx : x ∈ U := by
      rw [← SetLike.mem_coe, ← hU.range_fromSpec]
      exact ⟨p, rfl⟩
    obtain ⟨W, j, hW, t, ht⟩ :=
      (Scheme.Modules.Hom.epi_iff_locallySurjective S.g).mp hS.epi_g U s x hx
    obtain ⟨a, ha, mem⟩ := hU.exists_basicOpen_le ⟨x, hW⟩ hx
    have outside : p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen a := mem
    rw [hU.fromSpec_preimage_basicOpen] at outside
    apply outside
    apply sub
    have lift : liftsAt S.g s W := fun _ => ⟨t, ht⟩
    exact liftsAt_mono lift ha j
  have all : liftsAt S.g s (X.basicOpen (1 : Γ(X, U))) :=
    (show (1 : Γ(X, U)) ∈ I by rw [top]; exact Submodule.mem_top)
  rw [Scheme.basicOpen_one] at all
  obtain ⟨z, hz⟩ := all le_rfl
  exact ⟨z, hz.trans (rM_self S.X₃ le_rfl s)⟩

end AlgebraicGeometry.Scheme.Modules
