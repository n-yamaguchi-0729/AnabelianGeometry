/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackSectionTransposeSectionEqZeroIff
public import Nyll.SchemeTheory.Modules.ExteriorPower.ExteriorPowerMapAppUnitIotaMultiEqDetSmul
public import Nyll.SchemeTheory.Modules.Frames.BasisPullbackFieldPoint
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnSheafificationAdjunctionUnitIotaMulti
public import Nyll.SchemeTheory.Modules.Frames.LocallyFreeBasis
public import Nyll.SchemeTheory.Modules.Invertible.Determinant

/-! Detecting invertibility by the dual determinant section. -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

section CoordinateTests

variable {X : Scheme.{u}} {E F : X.Modules} {U : X.Opens} {n : ℕ}
  {K : Type u} [Field K] (s : Spec (.of K) ⟶ X) (hs : s.base (IsLocalRing.closedPoint K) ∈ U)

private def Coordinates (e : Fin n → Γ(E, U)) : Prop :=
  ∀ W : X.Opens, ∀ i : W ≤ U, ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(E, W),
    ∀ j, b j = E.presheaf.map (homOfLE i).op (e j)

private theorem shrink {V : X.Opens} (i : U ≤ V) {e : Fin n → Γ(E, V)}
    (h : Coordinates (E := E) e) :
    Coordinates (U := U) (n := n) (E := E) (fun j => E.presheaf.map (homOfLE i).op (e j)) := by
  intro W k
  obtain ⟨b, hb⟩ := h W (k.trans i)
  refine ⟨b, fun j => ?_⟩
  rw [hb, ← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp,
    Subsingleton.elim (homOfLE k ≫ homOfLE i) (homOfLE (k.trans i))]

private theorem line_coordinates {v : Γ(E, U)} (frame : IsFrameOn v U) :
    Coordinates (U := U) (E := E) (fun _ : Fin 1 => v) := by
  intro W i
  refine ⟨(Module.Basis.singleton (Fin 1) Γ(X, W)).map (frame.parametrization i i), fun j => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
  change (1 : Γ(X, W)) • E.presheaf.map (homOfLE i).op v = _
  rw [one_smul]

include hs in
private theorem cover_point : s ⁻¹ᵁ U = ⊤ := by
  have : Subsingleton (Spec (CommRingCat.of K)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  apply top_unique
  intro x _
  rw [Subsingleton.elim x (IsLocalRing.closedPoint K)]
  exact hs

theorem point_tests {A B : (Spec (.of K)).Modules} (g : A ⟶ B)
    {W : (Spec (.of K)).Opens} (full : W = ⊤) :
    (g = 0 ↔ ∀ z, g.app W z = 0) ∧
    (IsIso g ↔ Function.Bijective (g.app W)) := by
  have : Subsingleton (Spec (CommRingCat.of K)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have dichotomy (V : (Spec (.of K)).Opens) : V = W ∨ V = ⊥ := by
    by_cases h : (V : Set (Spec (.of K))).Nonempty
    · obtain ⟨x, hx⟩ := h
      rw [full]
      exact Or.inl (top_unique fun y _ => (Subsingleton.elim x y) ▸ hx)
    · exact Or.inr ((Opens.not_nonempty_iff_eq_bot V).mp h)
  have : Subsingleton Γ(Spec (.of K), ⊥) :=
    CommRingCat.subsingleton_of_isTerminal (Spec (CommRingCat.of K)).sheaf.isTerminalOfEmpty
  have : Subsingleton Γ(A, ⊥) := Module.subsingleton Γ(Spec (.of K), ⊥) Γ(A, ⊥)
  have : Subsingleton Γ(B, ⊥) := Module.subsingleton Γ(Spec (.of K), ⊥) Γ(B, ⊥)
  constructor
  · constructor
    · rintro rfl z
      rfl
    · intro hz
      apply hom_ext
      intro V
      rcases dichotomy V with rfl | rfl
      · ext z
        exact hz z
      · ext z
        exact Subsingleton.elim _ _
  · refine ⟨fun h => ConcreteCategory.bijective_of_isIso _, fun h => ?_⟩
    apply Hom.isIso_iff_isIso_app.mpr
    intro V
    rw [ConcreteCategory.isIso_iff_bijective]
    rcases dichotomy V with rfl | rfl
    · exact h
    · exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

private theorem unit_at_point {W : (Spec (.of K)).Opens} (full : W = ⊤)
    (r : Γ(Spec (.of K), W)) : IsUnit r ↔ r ≠ 0 := by
  subst W
  let e : Γ(Spec (.of K), ⊤) ≃+* K := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  have units : IsUnit (e r) ↔ IsUnit r := by
    refine ⟨fun h => ?_, fun h => h.map e⟩
    simpa only [RingEquiv.symm_apply_apply] using h.map e.symm
  rw [← units, isUnit_iff_ne_zero, map_ne_zero_iff e e.injective]

private theorem transported (φ : E ⟶ F) (z : Γ(E, U)) :
    ((pullback s).map φ).app (s ⁻¹ᵁ U)
      (((pullbackPushforwardAdjunction s).unit.app E).app U z) =
    ((pullbackPushforwardAdjunction s).unit.app F).app U (φ.app U z) := by
  have eq := (pullbackPushforwardAdjunction s).unit_naturality φ
  exact congrArg (fun k => Hom.app k U z) eq

include hs in
private theorem scalar_test (g : E ⟶ F) {v : Γ(E, U)} {w : Γ(F, U)}
    (hv : IsFrameOn v U) (hw : IsFrameOn w U) (a : Γ(X, U)) (eq : g.app U v = a • w) :
    (pullback s).map g = 0 ↔ s.app U a = 0 := by
  obtain ⟨b, hb⟩ := exists_basis_pullback_of_field_point (fun _ : Fin 1 => v)
    (line_coordinates hv) s hs
  obtain ⟨c, hc⟩ := exists_basis_pullback_of_field_point (fun _ : Fin 1 => w)
    (line_coordinates hw) s hs
  let G := (pullback s).map g
  have value : G.app (s ⁻¹ᵁ U) (b 0) = s.app U a • c 0 := by
    unfold G
    rw [hb, hc, transported, eq]
    exact Hom.app_smul _ a w
  change G = 0 ↔ _
  rw [(point_tests G (cover_point s hs)).1]
  constructor
  · intro zero
    have vanish : s.app U a • c 0 = 0 := value.symm.trans (zero (b 0))
    have coeff := congrArg (fun z => c.repr z 0) vanish
    simpa only [_root_.map_smul, Module.Basis.repr_self, _root_.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, map_zero, zero_apply] using coeff
  · intro zero z
    have rep := (b.sum_repr z).symm
    rw [Fin.sum_univ_one] at rep
    rw [rep, Hom.app_smul, value, zero, zero_smul, smul_zero]

include hs in
private theorem matrix_test (φ : E ⟶ F) (e : Fin n → Γ(E, U)) (f : Fin n → Γ(F, U))
    (he : Coordinates (E := E) e) (hf : Coordinates (E := F) f)
    (a : Matrix (Fin n) (Fin n) Γ(X, U)) (eq : ∀ j, φ.app U (e j) = ∑ i, a i j • f i) :
    IsIso ((pullback s).map φ) ↔ s.app U a.det ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_basis_pullback_of_field_point e he s hs
  obtain ⟨c, hc⟩ := exists_basis_pullback_of_field_point f hf s hs
  let L := PresheafOfModules.ExteriorPower.appₗ ((pullback s).map φ).val (op (s ⁻¹ᵁ U))
  have col (j : Fin n) : L (b j) = ∑ i, s.app U (a i j) • c i := by
    change ((pullback s).map φ).app (s ⁻¹ᵁ U) (b j) = _
    rw [hb, transported, eq]
    refine (map_sum (((pullbackPushforwardAdjunction s).unit.app F).app U).hom _ _).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc]
    exact Hom.app_smul _ _ _
  have matrix : LinearMap.toMatrix b c L = a.map (s.app U) := by
    ext i j
    erw [LinearMap.toMatrix_apply, col, c.repr_sum_self]
    rfl
  have det : (LinearMap.toMatrix b c L).det = s.app U a.det :=
    (congrArg Matrix.det matrix).trans (RingHom.map_det (s.app U).hom a).symm
  rw [(point_tests _ (cover_point s hs)).2, ← unit_at_point (cover_point s hs), ← det]
  change Function.Bijective L ↔ _
  exact ⟨fun h => LinearEquiv.isUnit_det (LinearEquiv.ofBijective L h) b c,
    fun h => (LinearEquiv.ofIsUnitDet h).bijective⟩

end CoordinateTests

theorem exists_pullbackSection_dual_det_eq_zero_iff_not_isIso
    {X : Scheme.{u}} {n : ℕ} {E F : X.Modules}
    (hE : Scheme.Modules.IsLocallyFreeOfRank n E) (hF : Scheme.Modules.IsLocallyFreeOfRank n F)
    (φ : E ⟶ F) (hdet : Nonempty (Scheme.Modules.det n F ≅ 𝟙_ X.Modules)) :
    ∃ θ : 𝟙_ X.Modules ⟶ Scheme.Modules.tensorDual (Scheme.Modules.det n E),
      ∀ (K : Type u) [Field K] (s : Spec (CommRingCat.of K) ⟶ X),
        Scheme.Modules.pullbackUnitHom s θ = 0 ↔ ¬ IsIso ((Scheme.Modules.pullback s).map φ) := by
  obtain ⟨triv⟩ := hdet
  let D := det n E
  let δ : D ⟶ det n F := (sheafifiedExteriorPower X n).map φ
  have line := isInvertible_det_of_isLocallyFreeOfRank hE
  let ev := (ihom.ev D).app (𝟙_ X.Modules)
  have : IsIso ev := line.isIso_ev_app_tensorUnit
  let t := inv ev ≫ δ ▷ tensorDual D
  let e := whiskerRightIso triv (tensorDual D) ≪≫ λ_ (tensorDual D)
  refine ⟨t ≫ e.hom, ?_⟩
  intro K _ s
  have transpose := line.pullbackSection_transposeSection_eq_zero_iff s δ t
    (IsIso.hom_inv_id_assoc ev _)
  erw [pullbackUnitHom_def, CategoryTheory.Functor.map_comp, ← Category.assoc,
    Preadditive.IsIso.comp_right_eq_zero]
  refine transpose.trans ?_
  let x := s.base (IsLocalRing.closedPoint K)
  obtain ⟨V, hx, v, hv⟩ := hE.exists_basis x
  obtain ⟨W, hy, w, hw⟩ := hF.exists_basis x
  let U := V ⊓ W
  have hs : x ∈ U := ⟨hx, hy⟩
  let p : Fin n → Γ(E, U) := fun j => E.presheaf.map (homOfLE (inf_le_left : U ≤ V)).op (v j)
  let q : Fin n → Γ(F, U) := fun j => F.presheaf.map (homOfLE (inf_le_right : U ≤ W)).op (w j)
  have hp : Coordinates (E := E) p := shrink (U := U) (E := E) inf_le_left (e := v) hv
  have hq : Coordinates (E := F) q := shrink (U := U) (E := F) inf_le_right (e := w) hw
  obtain ⟨b, hb⟩ := hw U inf_le_right
  let a : Matrix (Fin n) (Fin n) Γ(X, U) := fun i j => b.repr (φ.app U (p j)) i
  have expansion (j : Fin n) : φ.app U (p j) = ∑ i, a i j • q i := by
    refine (b.sum_repr _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [hb]
  rw [matrix_test s hs φ p q hp hq a expansion, not_not]
  exact scalar_test s hs δ (isFrameOn_sheafificationAdjunction_unit_iotaMulti p hp)
    (isFrameOn_sheafificationAdjunction_unit_iotaMulti q hq) a.det
    (exteriorPower_map_app_unit_iotaMulti_eq_det_smul φ p q a expansion)

end AlgebraicGeometry.Scheme.Modules
